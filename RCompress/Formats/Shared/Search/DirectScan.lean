import RCompress.Formats.Shared.Search.StaticMinimum

namespace RCompress.Shared.Search
open Brotli Brotli.Scalars

/-- Reference query. It tries original IDs in ascending order and
    uses no transform classification, key preparation or shift algebra. -/
def direct (d : Dictionary) (n : Nat) (out : Bytes) :=
  (List.range (d.capacity n)).find? (fun id => decide (d.get n id = some out))

theorem reference (rule : Policy) (d : Dictionary) (n : Nat) (out : Bytes) :
    search (compile rule d n) out = direct d n out := by
  cases h : search (compile rule d n) out with
  | none =>
    have miss := (unavailable ..).mp h
    symm
    exact List.find?_eq_none.mpr (fun i _ e => miss i (of_decide_eq_true e))
  | some i =>
    obtain ⟨lo,got,early⟩ := located h
    symm
    apply List.find?_eq_some_iff_getElem.mpr
    refine ⟨decide_eq_true got,i,by simpa using lo,by simp,?_⟩
    intro j less
    simp [early j less]

def trials (cap : Nat) (found : Option Nat) :=
  match found with
  | none => cap
  | some i => i+1

theorem checks (d : Dictionary) (n : Nat) (out : Bytes) :
    trials (d.capacity n) (direct d n out) ≤ d.capacity n ∧
    (direct d n out = none → trials (d.capacity n) (direct d n out) = d.capacity n) := by
  rw [← reference fewer]
  cases found : search (compile fewer d n) out with
  | none => exact ⟨Nat.le_refl _,fun _ => rfl⟩
  | some i => exact ⟨(located found).1,by simp⟩

end RCompress.Shared.Search
