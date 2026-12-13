import RCompress.Algorithms.Demand.DemandPrepare

namespace RCompress.LZ.Demand.Chain

def copies (d l m : Nat) := List.replicate m (Token.copy d l)

variable {b d l m cap : Nat} {g : Nat → Prop}

theorem relation :
    Closed cap g b (copies d l m) ↔
    ∀ j < m, ∀ k, 0 < k → k ≤ l → g (b+j*l+k) →
      ∀ i ∈ (Query.mk (b+j*l) (.copy d l) k).needs cap, g i := by
  induction m generalizing b with
  | zero => simp [copies,Closed]
  | succ m ih =>
    rw [copies,List.replicate_succ,Closed]
    change (∀ i, b < i → i ≤ b+l → g i → ∀ j ∈ (atPos b (.copy d l) i).needs cap, g j) ∧
      Closed cap g (b+l) (copies d l m) ↔ _
    rw [ih]
    constructor
    · rintro ⟨here,tail⟩ (_|j) hj k lo hi hit
      · simp only [Nat.zero_mul,Nat.add_zero] at *
        have e := here (b+k) (by omega) (by omega) hit
        rwa [atPos,Nat.add_sub_cancel_left] at e
      · rw [Nat.succ_mul,show b+(j*l+l) = b+l+j*l by omega] at hit ⊢
        exact tail j (by omega) k lo hi hit
    · intro ok
      constructor
      · intro i gt hi mem
        have e := ok 0 (by omega) (i-b) (by omega) (by omega)
        rw [Nat.zero_mul,Nat.add_zero,Nat.add_sub_of_le (by omega : b ≤ i)] at e
        exact e mem
      · intro j hj
        have e := ok (j+1) (by omega)
        rwa [Nat.succ_mul,show b+(j*l+l) = b+l+j*l by omega] at e

theorem separated {j t k r : Nat} (small : k ≤ l) (positive : 0 < r) (earlier : j < t) :
    b+j*l+k < b+t*l+r := by
  have h := Nat.mul_le_mul_right l (Nat.succ_le_of_lt earlier)
  rw [Nat.succ_mul] at h;omega

theorem unique {j t k r : Nat} (lk : 0 < k) (hk : k ≤ l) (lr : 0 < r) (hr : r ≤ l)
    (eq : b+j*l+k = b+t*l+r) : j = t ∧ k = r := by
  rcases Nat.lt_trichotomy j t with lt|same|gt
  · have := separated (b := b) hk lr lt;omega
  · subst j;omega
  · have := separated (b := b) hr lk gt;omega

theorem endpoints (closed : Closed cap g b (copies d l m))
    (positive : 0 < l) (final : g (b+m*l)) : ∀ j ≤ m, g (b+j*l) := by
  induction m with
  | zero => simpa using final
  | succ m ih =>
    have h := relation.mp closed
    have e := h m (by omega) l positive (Nat.le_refl _) (by rwa [Nat.succ_mul,← Nat.add_assoc] at final)
    have prev : g (b+m*l) := e _ (by
      simp only [Query.needs];split <;> simp)
    have earlier : Closed cap g b (copies d l m) := relation.mpr (fun j hj => h j (by omega))
    intro i hi
    by_cases last : i = m+1
    · rwa [last]
    · exact ih earlier prev i (by omega)

end RCompress.LZ.Demand.Chain
