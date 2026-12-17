import RCompress.Algorithms.Checkpoint.PositionCap
import RCompress.Algorithms.Checkpoint.RelativeBudget
import RCompress.Algorithms.Checkpoint.ShortestBase

namespace RCompress.LZ.Checkpoint
open Credit

variable {p : Limits} {h x : Bytes} {ts : List Token} {u w b : Nat}

theorem tighten (ok : Expands p h ts x) :
    Expands {p with window := (Credit.bill ts).reach} h ts x :=
  renew ok _ rfl rfl (Nat.le_refl _) rfl

theorem scanLE (ts : List Token) (b : Nat) (smaller : u ≤ w) :
    (effort u ts b).1 ≤ (effort w ts b).1 := by
  induction ts generalizing b with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    have := ih (b+t.size)
    rw [effort,effort]
    split <;> split <;> simp only <;> omega

theorem mass (ok : Expands p h ts x) (b : Nat) :
    (effort p.window ts b).2 = (visits b ts).length := by
  induction ok generalizing b with
  | nil => rfl
  | @cons h t ts y z first later ih =>
    rw [visits,List.length_append,effort]
    split
    · have a := portion first b
      have c := budget later (b+t.size)
      rw [← ih]
      simp only
      omega
    · simp only [ih]

theorem distanceBound (ok : Expands p h ts x) (b : Nat) :
    let d := (Credit.bill ts).reach
    remote d ts b = remote p.window ts b ∧
    (effort d ts b).1 ≤ min (effort p.window ts b).1 (d-b) ∧
    (effort d ts b).2 = (effort p.window ts b).2 := by
  intro d
  have high := (possible.mp ⟨_,ok⟩).2.2
  have a := tighten ok
  have len := (budget a b).1
  exact ⟨(shiftEq a b).trans (shiftEq ok b).symm,
    Nat.le_min.mpr ⟨scanLE _ _ high,Nat.le_trans len (Nat.min_le_right ..)⟩,
    (mass a b).trans (mass ok b).symm⟩

end RCompress.LZ.Checkpoint
