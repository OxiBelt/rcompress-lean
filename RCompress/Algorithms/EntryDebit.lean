import RCompress.Formats.Container.DirectoryItems

namespace RCompress.Container.Access

def width (w : Nat) := max 18 (min w 617)
def next (w : Nat) := retained (width w)

variable {s : Region} {w k n left : Nat} {r : Row}

theorem next_iff : next w s = some (r,n) ↔ Complete s r n := by
  rw [next,retained_eq (by unfold width;omega : 18 ≤ width w),staged_iff]

theorem progress (hit : next w s = some (r,n)) : (s.advance n).count+5 ≤ s.count := by
  have := complete_size (next_iff.mp hit)
  change s.count-n+5 ≤ s.count
  omega

def debit (w : Nat) (s : Region) (k : Nat) : Option Nat :=
  if s.count = 0 then some k
  else match _hit : next w s with
    | none => none
    | some (r,n) => if r.charge ≤ k then debit w (s.advance n) (k-r.charge) else none
termination_by s.count
decreasing_by have := progress _hit;omega

theorem debit_sound (s : Region) (k : Nat) (ok : debit w s k = some left) :
    ∃ rs, Items rs s.bytes ∧ volume rs + left = k := by
  rw [debit] at ok
  split at ok
  next empty =>
    cases ok
    have eq : s.bytes = [] := List.eq_nil_iff_length_eq_zero.mpr (by rw [Region.count_eq,empty])
    rw [eq];exact ⟨[],.nil,Nat.zero_add _⟩
  next more =>
    split at ok
    next => contradiction
    next row d hit =>
      split at ok
      next enough =>
        obtain ⟨xs,rest,item,rfl,eq⟩ := next_iff.mp hit
        obtain ⟨rs,valid,sum⟩ := debit_sound _ _ ok
        rw [(Region.exact eq).1] at valid
        rw [eq]
        exact ⟨_,.cons item valid,by rw [volume_cons];omega⟩
      next => contradiction
termination_by s.count
decreasing_by have := progress (by assumption);omega

theorem debit_full {xs : Bytes} {rs : List Row} (ok : Items rs xs) (input : s.bytes = xs)
    (fit : volume rs + left = k) (w : Nat) : debit w s k = some left := by
  induction ok generalizing s k with
  | nil =>
    have z : s.count = 0 := by rw [← Region.count_eq,input];rfl
    simp [volume] at fit
    rw [debit,ite_eq_left z,fit]
  | @cons row rs head rest one _ ih =>
    have hit : next w s = some (row,head.length) := next_iff.mpr ⟨_,_,one,rfl,input⟩
    have := progress hit
    rw [volume_cons] at fit
    rw [debit,ite_eq_right (by omega),hit]
    dsimp only
    rw [ite_eq_left (by omega : row.charge ≤ k)]
    exact ih (Region.exact input).1 (by omega)

theorem debit_iff :
    debit w s k = some left ↔ ∃ rs, Items rs s.bytes ∧ volume rs+left = k := by
  constructor
  · exact debit_sound s k
  · rintro ⟨_,ok,fit⟩;exact debit_full ok rfl fit w

end RCompress.Container.Access
