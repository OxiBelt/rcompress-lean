import RCompress.Formats.Deflate.TrimmedPrices

namespace RCompress.Deflate.Describe.Finite.All
open Joint

/-- Only the fifteen positive-width columns are queried. The
    fallback makes the higher-order equality unrestricted. -/
def rates (bs : List Batch) (r : Nat) : Tariff := fun w d =>
  if w < 16 then Number.Cut.total (model r w d) (group bs w)
  else Joint.rates bs r w d

def zeros (bs : List Batch) (r a c z : Nat) :=
  if c ≤ 7 then Number.Cut.total (repeated r a c z) (group bs 0)
  else Joint.zeros bs r a c z

theorem group_ok (bs : List Batch) {w : Nat} (small : w < 16) :
    LengthsOK (group bs w) := by
  intro b mem
  have same := beq_iff_eq.mp (List.mem_filter.mp mem).2
  rw [same]
  exact small

theorem rates_eq (bs : List Batch) (r : Nat) : rates bs r = Joint.rates bs r := by
  funext w d
  rw [rates]
  split
  next small =>
    rw [Number.Cut.same]
    have low : model r w d 18 ≤ 7 := by simp [model,show 18 ≠ w by omega]
    exact total_eq low (group_ok bs small)
  next => rfl

theorem zeros_eq (bs : List Batch) (r a c z : Nat) :
    zeros bs r a c z = Joint.zeros bs r a c z := by
  rw [zeros]
  split
  next small =>
    rw [Number.Cut.same]
    have low : repeated r a c z 18 ≤ 7 := small
    exact total_eq low (group_ok bs (by decide : 0 < 16))
  next => rfl

end RCompress.Deflate.Describe.Finite.All
