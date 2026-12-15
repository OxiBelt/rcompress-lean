import RCompress.Formats.Deflate.ExchangePairs

namespace RCompress.Deflate.Describe.Transpose

structure Move where
  i : Nat
  j : Nat
  u : Nat
  v : Nat
  deriving Repr, DecidableEq, BEq, Inhabited

namespace Move

def Legal (m : Move) (xs : List Nat) :=
  xs[m.i]? = some m.u ∧ xs[m.j]? = some m.v ∧ m.i < m.j ∧
  0 < m.u ∧ 0 < m.v ∧ m.u ≠ m.v

instance (m : Move) (xs : List Nat) : Decidable (Legal m xs) := by unfold Legal;infer_instance

def apply (m : Move) (xs : List Nat) := swap xs m.i m.j m.u m.v

variable {xs : List Nat} {m : Move}

theorem Legal.inside (ok : m.Legal xs) : m.i < xs.length ∧ m.j < xs.length :=
  ⟨(List.getElem?_eq_some_iff.mp ok.1).choose,(List.getElem?_eq_some_iff.mp ok.2.1).choose⟩

theorem Legal.perm (ok : m.Legal xs) : (m.apply xs).Perm xs :=
  reorders ok.1 ok.2.1 ok.2.2.1

theorem Legal.wider (ok : m.Legal xs) (ys : List Nat) : m.Legal (xs++ys) := by
  have bounds := ok.inside
  unfold Legal
  rw [List.getElem?_append_left bounds.1,List.getElem?_append_left bounds.2]
  exact ok

theorem Legal.append (ok : m.Legal xs) (ys : List Nat) :
    m.apply (xs ++ ys) = m.apply xs ++ ys := by
  rw [apply,swap,List.set_append_left _ _ ok.inside.1,
    List.set_append_left _ _ (by rw [List.length_set];exact ok.inside.2)]
  rfl

theorem Legal.safe (ok : m.Legal xs) : Compatible xs (m.apply xs) :=
  compatible ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2.1

end Move
end RCompress.Deflate.Describe.Transpose

namespace RCompress.Deflate.Describe.Transpose
open PrefixCode

variable {xs : List Nat} {i u : Nat}

theorem leaf (hit : xs[i]? = some u) (v k : Nat) :
    width (xs.set i v) k = if k = i then v else width xs k := by
  have live := (List.getElem?_eq_some_iff.mp hit).choose
  rw [width,List.getElem?_set]
  by_cases eq : k = i
  · simp [eq,live]
  · simp [Ne.symm eq,eq,width]

theorem alive (hit : xs[i]? = some u) {v : Nat} (pos : 0 < v) {k : Nat}
    (old : 0 < width xs k) : 0 < width (xs.set i v) k := by
  rw [leaf hit];split <;> assumption

theorem change_leaf (hit : xs[i]? = some u) (v : Nat) (events : List Nat) :
    (bill (xs.set i v) events : Int) - bill xs events = ((v:Int)-u)*events.count i := by
  induction events with
  | nil => simp [bill]
  | cons a events ih =>
    have same : width xs i = u := by rw [width,hit];rfl
    simp only [bill,List.map_cons,List.sum_cons] at ih ⊢
    rw [leaf hit,List.count_cons]
    by_cases eq : a = i
    · subst a
      simp only [same,↓reduceIte,beq_self_eq_true,Int.natCast_add,Int.natCast_one,Int.mul_add,
        Int.mul_one];omega
    · simp [eq];omega

def Move.delta (m : Move) (f : Nat → Nat) :=
  ((m.v:Int)-m.u) * f m.i + ((m.u:Int)-m.v) * f m.j

theorem Move.charge {m : Move} (ok : m.Legal xs) (events : List Nat) :
    (bill (m.apply xs) events : Int) - bill xs events = m.delta (events.count ·) := by
  have first := change_leaf ok.1 m.v events
  have last := change_leaf (other ok.2.1 ok.2.2.1 m.v) m.u events
  unfold Move.apply swap Move.delta
  dsimp only
  omega

end RCompress.Deflate.Describe.Transpose

namespace RCompress.Deflate.Describe.Transpose
open RCompress.Deflate.Dynamic PrefixCode

namespace Move

def add (m : Move) (k : Nat) : Move := ⟨k+m.i,k+m.j,m.u,m.v⟩

variable {m : Move} {xs : List Nat}

theorem before (ok : m.Legal xs) (pre : List Nat) : (m.add pre.length).Legal (pre++xs) := by
  refine ⟨?_,?_,Nat.add_lt_add_left ok.2.2.1 _,ok.2.2.2⟩
  · simp only [add,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,ok.1]
  · simp only [add,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,ok.2.1]

theorem prepend (m : Move) (pre xs : List Nat) :
    (m.add pre.length).apply (pre++xs) = pre ++ m.apply xs := by
  simp only [apply,swap,add,List.set_append_right _ _ (Nat.le_add_right ..),Nat.add_sub_cancel_left]

theorem keeps (ok : m.Legal xs) {k : Nat} (pos : 0 < width xs k) :
    0 < width (m.apply xs) k :=
  alive (other ok.2.1 ok.2.2.1 m.v) ok.2.2.2.1 (alive ok.1 ok.2.2.2.2.1 pos)

end Move

inductive Side where
  | literal
  | distance
  deriving Repr, BEq, DecidableEq, Inhabited

def Side.widths : Side → Books → List Nat
  | .literal,b => b.literals
  | .distance,b => b.distances

def Side.start : Side → Books → Nat
  | .literal,_ => 0
  | .distance,b => b.literals.length

def Side.events : Side → List LZ.Token → List Nat
  | .literal,ts => Training.left ts
  | .distance,ts => Training.right ts

structure Ticket where
  side : Side
  move : Move
  deriving Repr, BEq, DecidableEq, Inhabited

def Ticket.Valid (x : Ticket) (b : Books) := x.move.Legal (x.side.widths b)
instance (x : Ticket) (b : Books) : Decidable (x.Valid b) := by unfold Ticket.Valid;infer_instance

def Ticket.global (x : Ticket) (b : Books) := x.move.add (x.side.start b)

theorem capacity {xs ys : List Nat} (perm : ys.Perm xs) (n : Nat) : used ys n = used xs n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [used,used,ih,perm.count_eq]

theorem permuted {xs ys : List Nat} (perm : ys.Perm xs) (fit : Fits xs 15) : Fits ys 15 :=
  ⟨by rw [capacity perm];exact fit.1,fun k mem => fit.2 k (perm.mem_iff.mp mem)⟩

def revise (b : Books) (x : Ticket) (ok : x.Valid b) : Books :=
  match x with
  | ⟨.literal,m⟩ =>
    ⟨m.apply b.literals,b.distances,permuted (Move.Legal.perm ok) b.left,b.right⟩
  | ⟨.distance,m⟩ =>
    ⟨b.literals,m.apply b.distances,b.left,permuted (Move.Legal.perm ok) b.right⟩

end RCompress.Deflate.Describe.Transpose

namespace RCompress.Deflate.Describe.Transpose
open RCompress.Deflate.Dynamic PrefixCode Joint

variable {x : Ticket} {b : Books}

theorem allowed {xs ys : List Nat} (perm : ys.Perm xs) (ok : Accepted .complete xs) :
    Accepted .complete ys := by
  rcases ok with no|yes|⟨all,one⟩
  · contradiction
  · exact .inr (.inl ((capacity perm _).trans yes))
  · exact .inr (.inr ⟨List.all_eq_true.mpr fun _ mem =>
      List.all_eq_true.mp all _ (perm.mem_iff.mp mem),by rw [perm.count_eq];exact one⟩)

theorem retains (ok : x.Valid b) (size : CountsOK b)
    (legal : Legal .complete b.literals b.distances) :
    CountsOK (revise b x ok) ∧ Legal .complete (revise b x ok).literals (revise b x ok).distances := by
  rcases x with ⟨(_|_),m⟩
  · change m.Legal b.literals at ok
    exact ⟨by simpa only [CountsOK,revise,ok.perm.length_eq] using size,
      Move.keeps ok legal.1,allowed ok.perm legal.2.1,legal.2.2⟩
  · change m.Legal b.distances at ok
    exact ⟨by simpa only [CountsOK,revise,ok.perm.length_eq] using size,
      legal.1,legal.2.1,allowed ok.perm legal.2.2⟩

theorem overall (ok : x.Valid b) :
    (x.global b).Legal (input b) ∧ input (revise b x ok) = (x.global b).apply (input b) := by
  rcases x with ⟨(_|_),m⟩
  · change m.Legal b.literals at ok
    have base : m.add 0 = m := by simp [Move.add]
    simp only [Ticket.global,Side.start,base,revise,input]
    exact ⟨ok.wider _,(ok.append _).symm⟩
  · change m.Legal b.distances at ok
    exact ⟨Move.before ok _,(Move.prepend ..).symm⟩

theorem same (ok : x.Valid b) : Compatible (input b) (input (revise b x ok)) := by
  rw [(overall ok).2];exact (overall ok).1.safe

end RCompress.Deflate.Describe.Transpose

namespace RCompress.Deflate.Describe.Transpose
open RCompress.Deflate.Dynamic LZ PrefixCode

variable {x : Ticket} {b : Books} {ts : List Token} {h xs : Bytes}

theorem can_send (ok : x.Valid b) (path : Expands limits h ts xs) (send : Ready b.ll b.dd ts) :
    Ready (revise b x ok).ll (revise b x ok).dd ts := by
  obtain ⟨left,right⟩ := Training.active b send
  apply Training.ready _ path
  · intro w mem
    rcases x with ⟨(_|_),m⟩
    · exact Move.keeps ok (left _ mem)
    · exact left _ mem
  · intro w mem
    rcases x with ⟨(_|_),m⟩
    · exact right _ mem
    · exact Move.keeps ok (right _ mem)

def size (b : Books) (ts : List Token) := (body b.ll b.dd ts).length

theorem body_delta (ok : x.Valid b) (ts : List Token) :
    (size (revise b x ok) ts : Int) - size b ts =
      x.move.delta ((x.side.events ts).count ·) := by
  rw [size,size,Training.body_price,Training.body_price]
  rcases x with ⟨(_|_),m⟩
  · have h := Move.charge (m := m) (xs := b.literals) ok (Training.left ts)
    simp only [revise,Side.events]
    omega
  · have h := Move.charge (m := m) (xs := b.distances) ok (Training.right ts)
    simp only [revise,Side.events]
    omega

def weights (s : Side) (b : Books) (ts : List Token) :=
  histogram (s.widths b).length (s.events ts)

theorem frequency_delta (ok : x.Valid b) (ts : List Token) :
    x.move.delta (width (weights x.side b ts)) =
      (size (revise b x ok) ts : Int) - size b ts := by
  rw [body_delta ok ts,Move.delta,Move.delta,weights]
  have inside := Move.Legal.inside ok
  simp only [frequency _ inside.1,frequency _ inside.2]

end RCompress.Deflate.Describe.Transpose

namespace RCompress.Deflate.Describe.Transpose
open PrefixCode RCompress.Deflate.Dynamic

def tickets (s : Side) (b : Books) :=
  let xs := s.widths b
  let rows := xs.zipIdx
  (rows.flatMap fun (u,i) => rows.filterMap fun (v,j) =>
    if i < j ∧ 0 < u ∧ 0 < v ∧ u ≠ v then some (Ticket.mk s ⟨i,j,u,v⟩) else none)

theorem listed {b : Books} {x : Ticket} {s : Side} :
    x ∈ tickets s b ↔ x.side = s ∧ x.Valid b := by
  obtain ⟨t,⟨i,j,u,v⟩⟩ := x
  constructor
  · intro mem
    obtain ⟨⟨a,k⟩,left,seen⟩ := List.mem_flatMap.mp mem
    obtain ⟨⟨d,l⟩,right,hit⟩ := List.mem_filterMap.mp seen
    dsimp only at hit
    split at hit
    next ok =>
      cases hit
      exact ⟨rfl,List.mem_zipIdx_iff_getElem?.mp left,List.mem_zipIdx_iff_getElem?.mp right,ok⟩
    next => contradiction
  · rintro ⟨rfl,h,k,lt,pos,live,ne⟩
    exact List.mem_flatMap.mpr ⟨(u,i),List.mem_zipIdx_iff_getElem?.mpr h,
      List.mem_filterMap.mpr ⟨(v,j),List.mem_zipIdx_iff_getElem?.mpr k,
        ite_eq_left ⟨lt,pos,live,ne⟩⟩⟩

end RCompress.Deflate.Describe.Transpose
