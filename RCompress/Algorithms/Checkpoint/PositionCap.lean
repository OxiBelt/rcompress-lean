import RCompress.Algorithms.Checkpoint.LivePositions

namespace RCompress.LZ.Checkpoint
open Credit

/-- Count demands with multiplicity before relying on set insertion. -/
def visits (b : Nat) : List Token → List Nat
  | [] => []
  | t::ts => region b t ++ visits (b+t.size) ts

theorem visited (b j : Nat) (ts : List Token) : j ∈ visits b ts ↔ Touches ts (j+b) := by
  induction ts generalizing b with
  | nil => simp [visits,Touches]
  | cons t ts ih => rw [visits,List.mem_append,region_iff,ih,Touches,Nat.add_assoc]

theorem visitBound (ts : List Token) (b : Nat) :
    (visits b ts).length ≤ (Credit.bill ts).size := by
  induction ts generalizing b with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    rw [visits,List.length_append,Credit.cons,thenDo,Credit.size]
    exact Nat.add_le_add (region_length b t) (ih _)

theorem distinctBound (ts : List Token) : (indices ts).length ≤ (Credit.bill ts).size := by
  have sub : indices ts ⊆ visits 0 ts := fun j mem =>
    (visited 0 j ts).mpr (membership.mp mem)
  exact Nat.le_trans ((unique ts).length_le_of_subset sub) (visitBound ts 0)

theorem volume (n r : Nat) (ts : List Token) :
    (addresses n r ts).length ≤ max r (Credit.bill ts).size := by
  rw [addresses,unionList,List.length_append,List.length_range]
  have le := List.length_filter_le (fun j => decide (live n r ts ≤ j)) (indices ts)
  have := distinctBound ts
  unfold live residual at *
  omega

theorem seedBound (ts : List Token) : (Credit.bill ts).seed ≤ (Credit.bill ts).reach := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    rw [Credit.cons]
    cases t <;> simp only [thenDo,single] <;> omega

theorem keyBound {p : Limits} {h x : Bytes} {ts : List Token} {r : Nat}
    (ok : Expands p h ts x) (cap : r ≤ p.window) :
    (addresses h.length r ts).length ≤ min (min h.length p.window) (max r x.length) := by
  have n := extent h.length r ts
  have m := volume h.length r ts
  have seed := seedBound ts
  have le := (possible.mp ⟨_,ok⟩).2
  rw [Credit.count ok] at m
  unfold span residual at n
  omega

end RCompress.LZ.Checkpoint
