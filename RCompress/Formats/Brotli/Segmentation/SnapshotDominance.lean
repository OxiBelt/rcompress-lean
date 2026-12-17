import RCompress.Formats.Brotli.Segmentation.MaskBudget

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

namespace Bank

def Bill.better (a b : Bill) :=
  a.slots ≤ b.slots ∧ a.work ≤ b.work ∧ (a.slots < b.slots ∨ a.work < b.work)

def Efficient (w : WordList) (qs : List Request) (i : Nat) :=
  ∀ j, ¬ (price w j qs).better (price w i qs)

def Covers (w : WordList) (i : Nat) :=
  ∀ n, 4 ≤ n → n ≤ 31 → population w.depths n ≤ i

theorem progress (w : WordList) {a b : Nat} (lt : a < b) (k : Nat) :
    Page.usage w a k ≤ Page.usage w b k ∧
      (Page.usage w a k = Page.usage w b k →
       ∀ i, i < k → population w.depths (i+4) ≤ a) := by
  induction k with
  | zero => exact ⟨Nat.le_refl 0,by omega⟩
  | succ k ih =>
    have step (c : Nat) : Page.usage w c (k+1) =
        Page.usage w c k+min c (population w.depths (k+4)) := by
      simp [Page.usage,List.range_succ]
    rw [step,step]
    constructor
    · omega
    · intro eq i hi
      by_cases ik : i = k
      · subst i;omega
      · exact ih.2 (by omega) i (by omega)

theorem saturated {w : WordList} {a b : Nat} (covers : Covers w a) (le : a ≤ b)
    (qs : List Request) : price w a qs = price w b qs := by
  have same : Page.usage w a 28 = Page.usage w b 28 := by
    unfold Page.usage
    congr 1
    apply List.map_congr_left
    intro i hi
    have h := covers (i+4) (by omega) (by have := List.mem_range.mp hi;omega)
    omega
  have fixed : active w a = active w b := by
    funext x
    unfold active
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · omega
    · rintro ⟨lo,hi,_,v⟩
      have := covers x.1 lo hi
      omega
  simp only [price,same,fixed]

theorem sorted (w : WordList) (qs : List Request) {a b : Nat} (lt : a < b) :
    (price w a qs).slots < (price w b qs).slots ∨ price w a qs = price w b qs := by
  have h := progress w lt 28
  rcases Nat.lt_or_eq_of_le h.1 with strict | eq
  · exact .inl strict
  · apply Or.inr
    apply saturated _ (Nat.le_of_lt lt)
    intro n lo hi
    have := h.2 eq (n-4) (by omega)
    rwa [Nat.sub_add_cancel lo] at this

/-- A strict record in total work represents an efficient budget. After
    saturation multiple limits denote the same bill, counted once here. -/
theorem record (w : WordList) (qs : List Request) (i : Nat) :
    Efficient w qs i ↔ ∀ j, j < i →
      price w j qs = price w i qs ∨ (price w i qs).work < (price w j qs).work := by
  constructor
  · intro ok j small
    rcases sorted w qs small with loss | eq
    · exact .inr (Nat.lt_of_not_ge fun h => ok j ⟨Nat.le_of_lt loss,h,.inl loss⟩)
    · exact .inl eq
  · intro prior j wins
    unfold Bill.better at wins
    rcases Nat.lt_trichotomy j i with lt|eq|gt
    · rcases prior j lt with same|cheap
      · rw [same] at wins;omega
      · omega
    · subst i;omega
    · rcases sorted w qs gt with low|same
      · omega
      · rw [same] at wins;omega

end Bank

end Tile

end RCompress.Brotli.Segment
