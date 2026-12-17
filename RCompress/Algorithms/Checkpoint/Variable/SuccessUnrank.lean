import RCompress.Algorithms.Checkpoint.Variable.SuccessRank

namespace RCompress.LZ.Checkpoint.Variable
open Credit

def source (r : Nat) (ts : List Token) (i : Nat) :=
  let s := (Credit.bill ts).seed
  let c := residual r ts
  if c ≤ s then representative s r ts i else unnumber s (c-s) i

variable {p : Limits} {ts : List Token} {h : Bytes} {r i : Nat}

theorem sourceSpan (small : i < capacity r ts) :
    (Credit.bill ts).seed ≤ (source r ts i).length ∧
    (source r ts i).length ≤ max (Credit.bill ts).seed (residual r ts) := by
  unfold source
  dsimp only
  unfold capacity at small
  dsimp only at small
  split
  · rw [sizeRep]
    omega
  next high =>
    rw [ite_eq_right high] at small
    obtain ⟨lo,hi,_⟩ := realize small
    exact ⟨lo,by omega⟩

theorem fixedPoint (small : i < capacity r ts) :
    canonical r ts (source r ts i) = source r ts i := by
  simp [canonical,retain,Nat.sub_eq_zero_of_le (sourceSpan small).2]

theorem onto (small : i < capacity r ts) : label r ts (source r ts i) = i := by
  rw [label,fixedPoint small]
  unfold source
  unfold capacity at small
  dsimp only at small ⊢
  split
  next low =>
    rw [ite_eq_left low] at small
    exact valueRep (Nat.le_refl _) small
  next high =>
    rw [ite_eq_right high] at small
    exact (realize small).2.2

theorem restored (valid : Supported p ts) (a : (Credit.bill ts).seed ≤ h.length) (r : Nat) :
    observe p r (source r ts (label r ts h)) ts = observe p r h ts := by
  have small := bound a r
  exact (exactLabel valid (sourceSpan small).1 a r).mpr (onto small)

end RCompress.LZ.Checkpoint.Variable
