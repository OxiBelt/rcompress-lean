import RCompress.Algorithms.Reservation.ExtensionLimit

namespace RCompress.LZ.Reservation

def tight : Nat → List Nat
  | 0 => []
  | n+1 => (n+1)::tight n

theorem stepsTight (n : Nat) : Steps n (tight n) := by
  induction n with
  | zero => exact .zero
  | succ n ih => exact .more ih (Nat.lt_succ_self _)

theorem triangular (n : Nat) : 2*(tight n).sum = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tight,List.sum_cons,Nat.mul_add,ih,Nat.mul_succ (n+1),Nat.succ_mul n]
    omega

theorem forced {p : Budget} {v : Nat} {xs : List Nat} (ok : Valid p v xs)
    (limit : ∀ n, (p.cap n).held ≤ n) : xs = tight v := by
  induction xs generalizing v with
  | nil =>
    have eq : 0 = v := ok.1.last
    rw [← eq];rfl
  | cons y ys ih =>
    have eq : y = v := ok.1.last
    subst v
    obtain ⟨before,pay⟩ := prior ok
    have value : y = top ys+1 := by
      have lower := pay.1
      have upper : y ≤ (p.cap (top ys+1)).held := pay.2.1
      have := limit (top ys+1)
      omega
    rw [value,tight,← ih before]

theorem tightIff (n r : Nat) : Valid (fixed 1 2 r) n (tight n) ↔ n = 0 ∨ n+1 ≤ 2*r := by
  constructor
  · intro ok
    by_cases zero : n = 0
    · exact Or.inl zero
    have bound := finalBill ok (by omega)
    rw [fixedCap] at bound
    have le : 2*(tight n).sum ≤ 2*(r*n) := Nat.mul_le_mul_left _ bound
    rw [triangular,Nat.mul_comm n,← Nat.mul_assoc] at le
    exact Or.inr (Nat.le_of_mul_le_mul_right le (by omega))
  · intro cap
    induction n with
    | zero => exact start _
    | succ n ih =>
      apply more (ih (by omega))
      rw [Can,fixedCap,Bill.within]
      have h := triangular (n+1)
      rw [tight,List.sum_cons,Nat.mul_comm (n+1)] at h
      have product := Nat.mul_le_mul_right (n+1) (by omega : n+1+1 ≤ 2*r)
      rw [Nat.mul_assoc] at product
      simp only [Nat.one_mul]
      omega

theorem exactSpace (n r : Nat) :
    (∃ xs, Valid (fixed 1 2 r) n xs) ↔ n = 0 ∨ n+1 ≤ 2*r := by
  constructor
  · rintro ⟨xs,ok⟩
    have eq := forced ok (by intro i;rw [fixedCap];simp)
    exact (tightIff ..).mp (eq ▸ ok)
  · intro possible
    exact ⟨_,(tightIff ..).mpr possible⟩

end RCompress.LZ.Reservation
