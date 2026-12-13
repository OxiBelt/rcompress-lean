import RCompress.Algorithms.DynamicPaths
import RCompress.Formats.Deflate.Refit

namespace RCompress.Deflate.Reprice
open LZ RCompress.Deflate.Dynamic Wire

def accumulate (f : Bellman.Price) (ts : List Token) (n : Nat) :=
  ts.foldl (fun total t => total + f t) n

theorem count_sum (f : Bellman.Price) (ts : List Token) (n : Nat) :
    accumulate f ts n = n + Bellman.sum f ts := by
  induction ts generalizing n with
  | nil => rfl
  | cons t ts ih =>
    rw [accumulate,List.foldl_cons,← accumulate,ih,Bellman.sum_cons,Nat.add_assoc]

def size (b : Books) (header : Bits) (ts : List Token) :=
  let ls := b.literals.toArray
  let ds := b.distances.toArray
  accumulate (price ls ds 0) ts (3 + header.length + code ls 0 256)

variable {h xs : Bytes} {ts : List Token} {b : Books}

theorem size_eq (header : Bits) (ready : Ready b.ll b.dd ts) :
    size b header ts = 3 + header.length + (body b.ll b.dd ts).length := by
  simp only [size,count_sum,active (show 0 < PrefixCode.width b.literals 256 from ready.1),
    payload ready 0,paid,fees]
  omega

/-- Header and path always travel together. Every cost is certified
    against the unpadded bitstream. -/
structure State (t : Task h xs) where
  tokens : List Token
  book : Books
  header : Bits
  here : t.route tokens
  ready : Ready book.ll book.dd tokens
  complete : HeaderSpec .complete book header

variable {t : Task h xs}

def State.score (s : State t) := size s.book s.header s.tokens

def State.raw (s : State t) :=
  (Training.append 64 {} s.book (true :: false :: true :: s.header) s.tokens).finish

theorem State.correct (s : State t) :
    Stream .complete 32768 h xs s.raw ∧ s.raw.length = (s.score+7)/8 := by
  obtain ⟨valid,bits⟩ :=
    Training.append_eq 64 (true :: false :: true :: s.header) Writer.initial s.ready
  have wire : Block .complete 32768 0 h true xs
      (true :: false :: true :: (s.header ++ body s.book.ll s.book.dd s.tokens)) :=
    .dynamic s.complete ⟨_,body_encoding.mpr ⟨s.ready,rfl⟩,t.valid s.here⟩
  rw [raw,Writer.finish_eq valid,bits,score,size_eq _ s.ready]
  refine ⟨(StreamBits.last wire).pack,?_⟩
  rw [pack_length]
  change (((true :: false :: true :: (s.header ++ body s.book.ll s.book.dd s.tokens))).length+7)/8 = _
  simp only [List.length_cons,List.length_append];omega

def learn (t : Task h xs) (coder : Describe.Coder) (ts : List Token)
    (here : t.route ts) : State t :=
  let b := Training.train ts
  ⟨ts,b,coder.encode b,here,Training.trained (t.valid here),
    coder.ok b (Training.counts ts) (Training.legal ts)⟩

def freeze (t : Task h xs) (s : State t) : State t :=
  ⟨t.path s.book (hard xs),s.book,s.header,t.reaches ..,
    t.supported s.here s.ready,s.complete⟩

theorem frozen_minimum (s : State t) {other : List Token}
    (ok : t.route other) (possible : Ready s.book.ll s.book.dd other) :
    (freeze t s).score ≤ size s.book s.header other := by
  rw [State.score,size_eq _ (freeze t s).ready,size_eq _ possible]
  exact Nat.add_le_add_left (t.minimum ok possible) _

def prefer (x y : State t) := if y.score < x.score then y else x

theorem chosen (x y : State t) : (prefer x y).score = min x.score y.score := by
  rw [prefer]
  split <;> omega

inductive Policy where
  | strict
  | explore (fee : Nat)
  deriving Repr, DecidableEq

def pass (coder : Describe.Coder) (t : Task h xs) (s : State t) : Policy → State t
  | .strict =>
    let next := freeze t s
    prefer next (learn t coder next.tokens next.here)
  | .explore fee =>
    let trial := t.path s.book fee
    prefer s (learn t coder trial (t.reaches ..))

theorem no_regression (coder : Describe.Coder) (s : State t) (policy : Policy) :
    (pass coder t s policy).score ≤ s.score := by
  cases policy with
  | strict =>
    rw [pass,chosen]
    exact Nat.le_trans (Nat.min_le_left ..) (frozen_minimum s s.here s.ready)
  | explore fee => rw [pass,chosen];exact Nat.min_le_left ..

def search (coder : Describe.Coder) (t : Task h xs) (s : State t) (actions : List Policy) :=
  actions.foldl (pass coder t) s

theorem search_bound (coder : Describe.Coder) (s : State t) (actions : List Policy) :
    (search coder t s actions).score ≤ s.score := by
  induction actions generalizing s with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [search,List.foldl_cons,← search]
    exact Nat.le_trans (ih _) (no_regression ..)

end RCompress.Deflate.Reprice
