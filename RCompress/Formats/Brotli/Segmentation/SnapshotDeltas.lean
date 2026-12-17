import RCompress.Formats.Brotli.Segmentation.SnapshotDominance

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

namespace Bank

def columns (w : WordList) (i : Nat) :=
  ((List.range 28).filter fun j => i < population w.depths (j+4)).length

def legal (w : WordList) (r : Request) : Bool :=
  decide (4 ≤ r.1 ∧ r.1 ≤ 31 ∧ r.2 < population w.depths r.1)

def frequency (w : WordList) (qs : List Request) (i : Nat) :=
  (qs.filter fun r => legal w r && r.2 == i).length

theorem columnsEq (w : WordList) (i : Nat) :
    Page.usage w (i+1) 28 = Page.usage w i 28+columns w i := by
  unfold Page.usage columns
  generalize List.range 28 = rows
  induction rows with
  | nil => rfl
  | cons j js ih =>
    by_cases h : i < population w.depths (j+4)
    · simp [h];omega
    · simp [h];omega

theorem newly (w : WordList) (r : Request) (i : Nat) :
    (active w (i+1) r).toNat =
      (active w i r).toNat+(legal w r && r.2 == i).toNat := by
  by_cases valid : 4 ≤ r.1 ∧ r.1 ≤ 31 ∧ r.2 < population w.depths r.1
  · rcases Nat.lt_trichotomy r.2 i with lt|eq|gt
    · simp [active,legal,valid.1,valid.2.1,valid.2.2,lt,Nat.lt_succ_of_lt lt,Nat.ne_of_lt lt]
    · simp [active,legal,valid.1,valid.2.1,valid.2.2,←eq]
    · simp [active,legal,Nat.not_lt.mpr gt,Nat.not_lt.mpr (Nat.le_of_lt gt),beq_eq_false_iff_ne.mpr (Nat.ne_of_gt gt)]
  · have no (k : Nat) : active w k r = false := by
      simp only [active,decide_eq_false_iff_not]
      exact fun h => valid ⟨h.1,h.2.1,h.2.2.2⟩
    simp [no,legal,valid]

theorem increment (w : WordList) (qs : List Request) (i : Nat) :
    (price w (i+1) qs).hits = (price w i qs).hits+frequency w qs i := by
  simp only [price,frequency]
  induction qs with
  | nil => rfl
  | cons r qs ih =>
    have diff := newly w r i
    simp only [List.filter_cons]
    split <;> split <;> split <;> simp_all <;> omega

def tick (b : Bill) (add saved : Nat) : Bill :=
  ⟨b.slots+add,b.hits+saved,b.misses-saved⟩

theorem update (w : WordList) (qs : List Request) (i : Nat) :
    tick (price w i qs) (columns w i) (frequency w qs i) = price w (i+1) qs := by
  have inc := increment w qs i
  simp only [tick,price,columnsEq] at inc ⊢
  congr 1 <;> omega

theorem zero (w : WordList) (qs : List Request) : price w 0 qs = ⟨0,0,qs.length⟩ := by
  have no : active w 0 = fun _ => false := by funext r;simp [active]
  have none : Page.usage w 0 28 = 0 := by have := (Page.charges w 0 28).1;omega
  have nil : qs.filter (active w 0) = [] := by
    rw [no];induction qs <;> simp_all
  simp [price,nil,none]

end Bank

end Tile

end RCompress.Brotli.Segment
