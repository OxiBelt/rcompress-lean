import RCompress.Formats.Deflate.Learned.LearnedPriceDip

namespace RCompress.Deflate.Learned.Skyline
open LZ Wave Wave.Joint RCompress.Deflate.Dynamic

def order (b : Books) (w : Nat) : Preference Nat where
  le := Beats b w
  dec _ _ := inferInstance
  refl _ := ⟨Nat.le_refl _,Nat.le_refl _⟩
  trans one two := ⟨Nat.le_trans one.1 two.1,Nat.le_trans two.2 one.2⟩

def keep (b : Books) (w : Nat) (ds : List Nat) :=
  (order b w).prune (ds.filter fun d => decide (Live b d))

def Distinct (b : Books) (w : Nat) (ds : List Nat) :=
  (∀ d ∈ ds, Live b d) ∧ ds.Pairwise (order b w).apart

variable {b : Books} {w d e : Nat} {ds : List Nat}

theorem valid (b : Books) (w : Nat) (ds : List Nat) : Distinct b w (keep b w ds) := by
  have ok := (order b w).basic (ds.filter fun d => decide (Live b d))
  exact ⟨fun d h => of_decide_eq_true (List.mem_filter.mp (ok.valid d h)).2,ok.separate⟩

theorem covers {b : Books} {d : Nat} {ds : List Nat} (w : Nat) (yes : Live b d) (hit : d ∈ ds) :
    ∃ u ∈ keep b w ds, Beats b w u d :=
  ((order b w).basic _).covers d (List.mem_filter.mpr ⟨hit,decide_eq_true yes⟩)

theorem ordered (apart : (order b w).apart d e) (le : d ≤ e) :
    min w d < min w e ∧ fee b d < fee b e ∧ symbol d < symbol e ∧ d < w := by
  change ¬Beats b w d e ∧ ¬Beats b w e d at apart
  have mono : symbol d ≤ symbol e := Wire.Band.find_mono offsets le
  have ne : symbol d ≠ symbol e := by
    intro eq
    have same : fee b d = fee b e := by rw [fee,eq];rfl
    unfold Beats at apart
    omega
  unfold Beats at apart
  omega

theorem count (h : Distinct b w ds) : ds.length ≤ 27 := by
  have nd : (ds.map (fee b)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ h.2
    intro i j no eq
    rcases Nat.le_total (min w i) (min w j) with le|le
    · exact no.2 ⟨Nat.le_of_eq eq.symm,le⟩
    · exact no.1 ⟨Nat.le_of_eq eq,le⟩
  have yes : ∀ p ∈ ds.map (fee b), Has b p := by
    intro p hit
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hit
    exact (h.1 i mem).has
  simpa using at_most nd yes

end RCompress.Deflate.Learned.Skyline
