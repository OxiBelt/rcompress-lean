import RCompress.Formats.Brotli.Snapshots.IntervalPaths

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Ordinal

namespace Peak

inductive Side where
  | encoder
  | decoder
  deriving BEq,Repr,DecidableEq

def Side.fee : Side → State → List State → Nat
  | .encoder => skipped
  | .decoder => probes

def Side.price : Side → Nat × Nat → Nat
  | .encoder => Prod.fst
  | .decoder => Prod.snd

def maximum (f : State → Nat) : List State → Nat
  | [] => 0
  | r::rs => max (f r) (maximum f rs)

theorem upper (f : State → Nat) {r : State} {rs : List State} (mem : r ∈ rs) :
    f r ≤ maximum f rs := by
  induction rs with
  | nil => contradiction
  | cons x xs ih =>
    rw [maximum]
    rcases List.mem_cons.mp mem with rfl|h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem attained (f : State → Nat) {rs : List State} (nonempty : 0 < rs.length) :
    ∃ r ∈ rs, f r = maximum f rs := by
  induction rs with
  | nil => contradiction
  | cons x xs ih =>
    rw [maximum]
    by_cases h : maximum f xs ≤ f x
    · exact ⟨x,List.mem_cons_self,(Nat.max_eq_left h).symm⟩
    · have pos : 0 < xs.length := by
        cases xs with
        | nil => exact False.elim (h (Nat.zero_le _))
        | cons _ _ => exact Nat.zero_lt_succ _
      obtain ⟨r,mem,eq⟩ := ih pos
      exact ⟨r,List.mem_cons_of_mem _ mem,by omega⟩

def choice (side : Side) (previous : State → Nat) (rs : List State) (r : State) :=
  side.fee r rs + previous r

def liftRow (side : Side) (n : Nat) (prev : Array Nat) : Array Nat :=
  (Array.range 12).map fun i =>
    let rs := edges n (state i)
    maximum (choice side (Snapshots.read prev) rs) rs

def rows (side : Side) : Nat → Array Nat
  | 0 => Array.replicate 12 0
  | n+1 => liftRow side n (rows side n)

def peak (side : Side) (n : Nat) := Snapshots.read (rows side n)

theorem base (side : Side) (q : State) : peak side 0 q = 0 := by
  simp only [peak,Snapshots.read,rows,Array.getElem?_replicate]
  split <;> rfl

theorem equation (side : Side) (n : Nat) {q : State} (v : Valid q) :
    peak side (n+1) q =
      maximum (choice side (peak side n) (edges n q)) (edges n q) := by
  simp [peak,Snapshots.read,rows,liftRow,(fits v).1,(fits v).2]

theorem bounds (side : Side) (xs : Bytes) {q : State} (v : Valid q) :
    side.price (costs xs.length q xs) ≤ peak side xs.length q := by
  induction xs generalizing q with
  | nil => cases side <;> simp [base,costs,Side.price]
  | cons x xs ih =>
    have e := complete q xs.length x
    have rest := ih (reachable v e)
    rw [List.length_cons,equation side _ v]
    refine Nat.le_trans ?_ (upper _ e)
    cases side <;> exact Nat.add_le_add_left rest _
end Peak

end Ordinal

end RCompress.Brotli.Snapshots
