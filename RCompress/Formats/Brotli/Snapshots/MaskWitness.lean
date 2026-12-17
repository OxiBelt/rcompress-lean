import RCompress.Formats.Brotli.Snapshots.ClippedEdges

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

def Possible (n : Nat) (q : State) (p : Pair) : Prop :=
  ∃ xs : Bytes, xs.length = n ∧ observe q xs = p

def emit (q : State) (p : Pair) : Pair :=
  (decide (q.1 = 0) :: p.1,decide (q.2 = 0) :: p.2)

def tail (p : Pair) : Pair := (p.1.tail,p.2.tail)

theorem cancel (q : State) (p : Pair) : tail (emit q p) = p := rfl

theorem cons (q : State) (x : UInt8) (xs : Bytes) :
    observe q (x :: xs) = emit q (observe (child xs.length q (Joint.tag x)) xs) := by
  rw [child,clipped]
  rfl

theorem nil (q : State) (p : Pair) : Possible 0 q p ↔ p = ([],[]) := by
  constructor
  · rintro ⟨xs,h,rfl⟩;rw [List.length_eq_zero_iff.mp h];rfl
  · rintro rfl;exact ⟨[],rfl,rfl⟩

theorem peel (n : Nat) (q : State) (p : Pair) :
    Possible (n+1) q p ↔
      ∃ r ∈ edges n q, ∃ z, Possible n r z ∧ emit q z = p := by
  constructor
  · rintro ⟨_ | ⟨x,xs⟩,length,rfl⟩
    · contradiction
    · have h := Nat.succ.inj length
      refine ⟨_,complete q n x,_,⟨xs,h,rfl⟩,?_⟩
      rw [cons,h]
  · rintro ⟨r,hit,z,⟨xs,len,rfl⟩,rfl⟩
    obtain ⟨x,rfl⟩ := member.mp hit
    exact ⟨x::xs,by simp [len],by rw [cons,len]⟩

theorem recover {n : Nat} {q r : State} {p : Pair} (edge : r ∈ edges n q)
    (ok : Possible n r p) : arrival p = r := by
  obtain ⟨xs,len,rfl⟩ := ok
  rw [visible,len,fixed edge]

theorem deterministic (n : Nat) (q : State) (p : Pair) :
    Possible (n+1) q p ↔
      emit q (tail p) = p ∧ arrival (tail p) ∈ edges n q ∧
      Possible n (arrival (tail p)) (tail p) := by
  rw [peel]
  constructor
  · rintro ⟨r,h,z,v,rfl⟩
    rw [cancel,recover h v]
    exact ⟨rfl,h,v⟩
  · rintro ⟨eq,mem,ok⟩;exact ⟨_,mem,_,ok,eq⟩

def heads (q : State) (p : Pair) :=
  p.1.head? == some (decide (q.1 = 0)) && p.2.head? == some (decide (q.2 = 0))

theorem heads_iff (q : State) (p : Pair) : heads q p ↔ emit q (tail p) = p := by
  obtain ⟨s,f⟩ := p
  cases s <;> cases f <;> simp [heads,emit,tail]
  exact and_congr eq_comm eq_comm

def accepts : Nat → State → Pair → Bool
  | 0, _, p => p == ([],[])
  | n+1, q, p =>
    let rest := tail p
    let r := arrival rest
    heads q p && (edges n q).contains r && accepts n r rest

theorem accepts_iff (n : Nat) (q : State) (p : Pair) :
    accepts n q p ↔ Possible n q p := by
  induction n generalizing q p with
  | zero => simp [accepts,nil]
  | succ n ih => simp [accepts,heads_iff,deterministic,ih,and_assoc]

end RCompress.Brotli.Snapshots
