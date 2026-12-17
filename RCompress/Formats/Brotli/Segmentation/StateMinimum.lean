import RCompress.Formats.Brotli.Segmentation.StableLayer

namespace RCompress.Brotli.Segment

def limitAt (op : Rewrite) := match op with | .ferment => 6 | .shift _ => 12
def radius (op : Rewrite) := match op with | .ferment => 5 | .shift _ => 9
def fixedSize (op : Rewrite) := match op with | .ferment => 22 | .shift _ => 233
def allSize (op : Rewrite) := match op with | .ferment => 24 | .shift _ => 236

theorem widthPos (op : Rewrite) : 0 < width op := by cases op <;> simp [width]

theorem certified (op : Rewrite) :
    verifies (width op) (radius op) (limitAt op) ∧
    (algebra (width op)).length = allSize op ∧
    ∀ i : Fin (width op), (saturated (width op) i.val).length = fixedSize op := by
  cases op with
  | ferment => exact fermentLayers.2
  | shift _ => exact shiftLayers.2

theorem full (op : Rewrite) (n : Nat) (hi : radius op ≤ n) :
    catalogue (width op) n = algebra (width op) :=
  (certificate (widthPos op) (certified op).1).2 n hi

theorem long (op : Rewrite) (n : Nat) (hi : limitAt op ≤ n) :
    states (width op) n = saturated (width op) ((n-limitAt op)%width op) := by
  have eq := (certificate (widthPos op) (certified op).1).1 (n-limitAt op)
  rw [Nat.add_sub_of_le hi] at eq
  exact eq

theorem size (op : Rewrite) (n : Nat) (hi : limitAt op ≤ n) :
    (states (width op) n).length = fixedSize op := by
  rw [long op n hi]
  exact (certified op).2.2 ⟨_,Nat.mod_lt _ (widthPos op)⟩

theorem range (op : Rewrite) (c : Nat) :
    (∃ n, Can (width op) n c) ↔ c ∈ algebra (width op) := by
  constructor
  · rintro ⟨n,occurs⟩
    rw [← full op (n+radius op) (by omega),catalogueExact]
    exact ⟨n,by omega,occurs⟩
  · rw [← full op (radius op) (Nat.le_refl _),catalogueExact]
    rintro ⟨n,_,hit⟩
    exact ⟨_,hit⟩

theorem pointwise (op : Rewrite) (c : Nat) :
    (∃ n, Can (width op) n c) ↔ c < width op ^ width op ∧
      (collision (width op) c ∨ ∃ i < width op, c = turn (width op) i) := by
  simp [range op c,algebra,List.any_eq_true]

theorem strict (op : Rewrite) :
    (catalogue (width op) (radius op-1)).length < allSize op ∧
    (states (width op) (limitAt op-1)).length < fixedSize op := by
  cases op with
  | ferment =>
    change (catalogue 3 4).length < 24 ∧ (states 3 5).length < 22
    rw [fermentPeak.1,fermentPeak.2.2.1]
    decide
  | shift _ =>
    change (catalogue 4 8).length < 236 ∧ (states 4 11).length < 233
    rw [shiftPeak.1,shiftPeak.2.2.1]
    decide

end RCompress.Brotli.Segment
