import RCompress.Formats.Zstd.Sizing
import RCompress.Algorithms.AliasMask

namespace RCompress.Zstd.Preview
open Group RCompress.Zstd.Quotient

/-- Keep enough information to materialize one winning offer.
    No speculative FSE payload or bit list is kept here. -/
structure Ticket where
  lit : Bytes
  commands : List Sequence
  next : Tracks
  bytes : Nat

def Ticket.render (t : Ticket) : Offer :=
  ⟨Literals.store t.lit ++ Group.pack t.commands,t.next⟩

def Ticket.Predicts (t : Ticket) (o : Offer) :=
  t.render = o ∧ t.bytes = o.payload.length

def issue (old : Tracks) (pool : Bytes) (litCost : Nat) (qs : List Sequence) : Ticket :=
  let values := (DP.coded true old.repeats qs).getD qs
  let next := Tracks.mk (endpoint old.repeats qs) old.tree (tables old.tables qs)
  ⟨pool,values,next,litCost + sectionSize (Quotient.tally values)⟩

def propose (src : Source) (old : Tracks) (xs : Bytes) : Ticket :=
  let ts := src.tokens xs
  let pool := Group.pool ts
  issue old pool (literalSize pool) (groups 0 ts)

theorem propose_exact (src : Source) (old : Tracks) (xs : Bytes) (fit : xs.length ≤ 131072) :
    (propose src old xs).Predicts ((engine src true).propose old xs) := by
  have ok := section_ok true old.tables (projected src .rfc old.repeats [] fit) fit
  have sized := size_eq ok.2.2.2.2
  simp only [Ticket.Predicts,propose,issue,Ticket.render,engine,Group.propose,literal_eq,
    DP.coded_eq,optimize,↓reduceIte,List.length_append,Group.sequences] at sized ⊢
  rw [sized]
  simp

def prefer (a b : Ticket) := if b.bytes < a.bytes then b else a

theorem prefer_exact {a b : Ticket} {x y : Offer} (left : a.Predicts x) (right : b.Predicts y) :
    (prefer a b).Predicts (Group.prefer x y) := by
  rw [prefer,Group.prefer,left.2,right.2]
  split
  · exact right
  · exact left

structure Scheme where
  eager : Engine
  forecast : Tracks → Bytes → Ticket
  exact : ∀ old xs, xs.length ≤ 131072 → (forecast old xs).Predicts (eager.propose old xs)

def scheme (src : Source) : Scheme :=
  ⟨engine src true, propose src,propose_exact src⟩

def combine (a b : Scheme) : Scheme where
  eager := portfolio a.eager b.eager
  forecast old xs := prefer (a.forecast old xs) (b.forecast old xs)
  exact old xs small := prefer_exact (a.exact old xs small) (b.exact old xs small)

def select (p : Scheme) (s : Tracks) (xs : Bytes) (last : Bool) : Block × Tracks :=
  let t := p.forecast s xs
  let seed := selectBlock last xs
  if t.bytes < seed.payload.length then
    ((t.render).block last,t.next)
  else (seed,s)

theorem selected (p : Scheme) (s : Tracks) (xs : Bytes) (last : Bool)
    (small : xs.length ≤ 131072) : select p s xs last = pick p.eager s xs last := by
  obtain ⟨eq,len⟩ := p.exact s xs small
  simp only [select,pick,len,← eq]
  rfl

def emit (p : Scheme) (b : Nat) (s : Tracks) (xs : Bytes) (acc : List Block) : Nat → List Block
  | 0 => ((select p s xs true).1 :: acc).reverse
  | n+1 =>
    let parts := xs.splitAt b
    let first := select p s parts.1 false
    emit p b first.2 parts.2 (first.1 :: acc) n

theorem emit_eq (p : Scheme) {b n : Nat} (small : b ≤ 131072) {xs : Bytes}
    (fit : xs.length ≤ (n+1)*b) (s : Tracks) (acc : List Block) :
    emit p b s xs acc n = Group.emit p.eager b s xs acc n := by
  induction n generalizing s xs acc with
  | zero =>
    simp only [Nat.zero_add,Nat.one_mul] at fit
    rw [emit,Group.emit,selected _ _ _ _ (Nat.le_trans fit small)]
  | succ n ih =>
    rw [Nat.succ_mul] at fit
    have le : (xs.take b).length ≤ 131072 := by rw [List.length_take];omega
    have bound : (xs.drop b).length ≤ (n+1)*b := by rw [List.length_drop];omega
    simp only [emit,Group.emit,List.splitAt_eq,selected _ _ _ _ le,ih bound]

def frame (p : Scheme) (b : Nat) (xs : Bytes) :=
  plainHeader.bytes ++ body (emit p (width b) noTracks xs [] (turns xs (width b)))

theorem frame_eq (p : Scheme) (b : Nat) (xs : Bytes) :
    frame p b xs = Group.frame p.eager b xs := by
  rw [frame,emit_eq p (b := width b) (Nat.min_le_left ..) (enough xs b)]
  rfl

theorem lossless (p : Scheme) (b : Nat) (w : WindowRule) {xs : Bytes} {k : Nat}
    (fit : xs.length ≤ k) :
    decode (profile w) k (frame p b xs) = some xs := by
  rw [frame_eq]
  exact Group.roundtrip _ _ _ fit

end RCompress.Zstd.Preview
