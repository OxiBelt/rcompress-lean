import RCompress.Formats.Brotli.WindowClass
import RCompress.Core.Numbering

namespace RCompress.Brotli.Resize
open RCompress

def request (a : Window) (i : Nat) : Window := ⟨10+i,a.large⟩

/-- A high label is realized at just one byte beyond the old
    window. Lower labels have a local-copy witness. -/
def edge (a : Window) (i : Nat) := min (request a i).size (a.size+1)

def singleton (a : Window) (i : Nat) := [Site.mk (edge a i) (edge a i)]

variable {shared : Bool} {a : Window} {i j : Nat}

theorem offered (ok : a.Valid shared) (lt : i < count a) :
    (request a i).Valid shared := by
  have hi := (range ok).2.2
  have cap := ok.2
  unfold count at lt
  unfold maximum at hi
  change 10 ≤ 10+i ∧ if a.large then shared = true ∧ 10+i ≤ 62 else 10+i ≤ 24
  cases e : a.large <;> simp [e] at hi cap ⊢ <;> grind

theorem begins (ok : a.Valid shared) :
    exponent (a.size+1) = a.bits+1 := by
  have le := (exponent_iff ok (n := a.size+1))
  have above := Nat.pow_le_pow_right (by decide : 0 < 2) ok.1
  have less : a.size+1+15 < 2^(a.bits+1) := by rw [Nat.pow_succ]; unfold Window.size; omega
  have log := (Nat.log2_lt (by omega : a.size+1+15 ≠ 0)).mpr less
  have low := ok.1
  unfold exponent at *
  omega

theorem realize (ok : a.Valid shared) (lt : i < count a) :
    label a (bound (singleton a i)) = i := by
  have hi : 10+i ≤ last a := by unfold count at lt; omega
  have short : 10+i ≤ a.bits+1 := Nat.le_trans hi (Nat.min_le_right ..)
  have exp : exponent (request a i).size = 10+i := retract (offered ok lt)
  have target : exponent (edge a i) = 10+i := by
    rw [edge]
    rcases Nat.le_total (request a i).size (a.size+1) with small|large
    · rwa [Nat.min_eq_left small]
    · have h := mono large
      rw [begins ok,exp] at h
      rw [Nat.min_eq_right large,begins ok]
      omega
  simp [label,singleton,bound,need,target,Nat.min_eq_right hi]

theorem distinguish (ok : a.Valid shared) (lt : i < j) (cap : j < count a) :
    ∃ b, b.Valid shared ∧ b.large = a.large ∧ answers a i b ≠ answers a j b := by
  have hi : 10+j ≤ a.bits+1 := by unfold count last at cap; omega
  by_cases pin : a.bits < 10+j
  · refine ⟨request a j,offered ok cap,rfl,?_⟩
    simp [answers,pin,request,show ¬a.bits < 10+i by omega]
    grind
  · refine ⟨request a i,offered ok (Nat.lt_trans lt cap),rfl,?_⟩
    simp [answers,pin,request,show ¬a.bits < 10+i by omega,lt]

theorem minimum {m : Nat} (ok : a.Valid shared) (k : Nat)
    (store : List Site → Nat) (fits : ∀ xs, store xs < m)
    (works : ∀ xs ys, store xs = store ys → ∀ b : Window, b.Valid shared → b.large = a.large →
      (Stable k a.size b.size xs ↔ Stable k a.size b.size ys)) :
    count a ≤ m := by
  let f := fun i : Fin (count a) => store (singleton a i.val)
  have apart (i j : Fin (count a)) (lt : i.val < j.val) : f i ≠ f j := by
    intro eq
    obtain ⟨b,legal,mode,diff⟩ := distinguish ok lt j.isLt
    have same := works _ _ eq b legal mode
    rw [← governs ok legal mode,← governs ok legal mode,realize ok i.isLt,realize ok j.isLt] at same
    exact diff (Bool.eq_iff_iff.mpr same)
  apply (Numbering.numbers (count a) (extent ok).1).minimum f _ m (fun _ => fits _)
  intro i j eq
  exact Fin.ext (Nat.le_antisymm
    (Nat.le_of_not_lt (fun lt => apart j i lt eq.symm))
    (Nat.le_of_not_lt (fun lt => apart i j lt eq)))

end RCompress.Brotli.Resize
