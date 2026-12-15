import RCompress.Algorithms.CountCorners

namespace RCompress.Deflate.Describe.Line

def menu (a : Row) := [0, whole a, ceiling a].map (narrow a)
def candidates (a : Row) := (menu a).filter fun z => decide (Fits a z)
def pick (a : Row) := (candidates a).minOn? (charge a)

variable {a : Row} {z v : Pick}

theorem member : v ∈ candidates a ↔
    (v = narrow a 0 ∨ v = narrow a (whole a) ∨ v = narrow a (ceiling a)) ∧ Fits a v := by
  simp [candidates,menu]

theorem cover (wide : 3 ≤ a.span) (ok : Fits a z) (low : a.need ≤ a.room) :
    ∃ v ∈ candidates a, charge a v ≤ charge a z := by
  by_cases enough : a.need ≤ a.span*z.repeats
  · have best := right wide ok enough
    exact ⟨_,member.mpr ⟨.inr (.inr rfl),best.1⟩,best.2⟩
  · have first := ok.1
    have direct := ok.2.2.1
    by_cases free : z.repeats = 0
    · have best := trim ok
      rw [free] at best
      exact ⟨_,member.mpr ⟨.inl rfl,best.1⟩,best.2⟩
    have enabled := ok.2.2.2
    rcases Nat.le_total (a.span*a.direct) a.repeatFee with expensive|cheap
    · have best := singles ok low (by omega) expensive
      exact ⟨_,member.mpr ⟨.inl rfl,best.1⟩,best.2⟩
    · have best := segment wide ok low (by omega) (by omega) cheap
      exact ⟨_,member.mpr ⟨.inr (.inl rfl),best.1⟩,best.2⟩

theorem sound (got : pick a = some z) : Fits a z :=
  (member.mp (List.minOn?_mem got)).2

theorem minimum (wide : 3 ≤ a.span) (low : a.need ≤ a.room) (ok : Fits a z) :
    ∃ v, pick a = some v ∧ charge a v ≤ charge a z := by
  obtain ⟨v,mem,le⟩ := cover wide ok low
  exact ⟨_,List.minOn?_eq_some_minOn (List.ne_nil_of_mem mem),
    Nat.le_trans (List.apply_minOn_le_of_mem mem) le⟩

theorem impossible (wide : 3 ≤ a.span) (low : a.need ≤ a.room) :
    pick a = none ↔ ¬∃ z, Fits a z := by
  constructor
  · rintro miss ⟨z,valid⟩
    obtain ⟨v,sure,_⟩ := minimum wide low valid
    rw [miss] at sure;contradiction
  · intro no
    cases actual : pick a with
    | none => rfl
    | some v => exact False.elim (no ⟨_,sound actual⟩)

end RCompress.Deflate.Describe.Line
