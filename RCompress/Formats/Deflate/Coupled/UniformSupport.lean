import RCompress.Formats.Deflate.Coupled.SingleSegment
import RCompress.Cost.FloorLeaves

namespace RCompress.Deflate.Coupled.Band
open RCompress.Deflate.Dynamic RCompress.Deflate.Dynamic.Floor Wire PrefixCode

variable {xs : List Nat} {i j : Nat}

theorem mass (low : ∀ w ∈ xs, 0 < w → w ≤ 4) :
    Floor.support xs * 2048 ≤ used xs 15 := by
  induction xs with
  | nil => simp [Floor.support]
  | cons w xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp low
    have more := ih tail
    rw [PM.contribution]
    by_cases pos : 0 < w
    · have a := head pos
      have big : 2048 ≤ 2^(15-w) :=
        Nat.pow_le_pow_right (n := 2) (by decide) (show 11 ≤ 15-w by omega)
      rw [ite_eq_left (And.intro pos (by omega))]
      have eq : Floor.support (w::xs) = Floor.support xs + 1 := by simp [Floor.support,pos]
      rw [eq,Nat.add_mul,Nat.one_mul]
      exact Nat.add_le_add more big
    · have eq : Floor.support (w::xs) = Floor.support xs := by simp [Floor.support,pos]
      rw [eq]
      exact Nat.le_trans more (Nat.le_add_right _ _)

theorem interval (h : ∀ k, i ≤ k → k ≤ j → 0 < width xs k) :
    j+1 ≤ Floor.support xs+i := by
  induction xs generalizing i j with
  | nil =>
    by_cases le : i ≤ j
    · have := h j le (Nat.le_refl _)
      simp [width] at this
    · omega
  | cons x xs ih =>
    by_cases start : i = 0
    · subst i
      have pos : 0 < x := h 0 (Nat.le_refl _) (Nat.zero_le _)
      have add : Floor.support (x::xs) = Floor.support xs + 1 := by
        simp [Floor.support,pos]
      rw [add]
      cases j with
      | zero => omega
      | succ j =>
        have := ih (i := 0) (j := j) (fun k _ le => h (k+1) (by omega) (by omega))
        omega
    · cases j with
      | zero => omega
      | succ j =>
        have := ih (i := i-1) (j := j) (fun k a e => h (k+1) (by omega) (by omega))
        simp only [Floor.support,List.countP_cons] at this ⊢
        omega

theorem solid {ll dd : List Nat} {s : Totals} (cover : Cover 0 (ll++dd) s j)
    (one : s.direct ≤ 1) (lit : 0 < width ll i) (last : 0 < width ll 256)
    (fit : Fits ll 15) (legal : Accepted .complete ll)
    (cap : Floor.support ll ≤ 25) : 241 ≤ i ∧ Floor.support ll ≤ 16 := by
  obtain ⟨⟨v,same⟩,all⟩ := regular cover one lit last
  have len := interval all
  by_cases tall : 5 ≤ v
  · have many := leaves (t := 5) (by decide) (by decide)
      (fun w mem on => (same w mem on).symm ▸ tall) legal
    have := sizePos last
    omega
  have m := mass (xs := ll) (fun w mem on => by have := same w mem on;omega)
  have := fit.1
  omega

end RCompress.Deflate.Coupled.Band
