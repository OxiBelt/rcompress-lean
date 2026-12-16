import RCompress.Formats.Brotli.Scalars.CandidateMeet

namespace RCompress.Brotli.Scalars

namespace Mask

theorem decode {a b : Mask} (width : a.step = b.step) (key : a.key = b.key) : a = b := by
  cases a <;> cases b <;> simp [step,Mask.key,Fin.ext_iff] at * <;> assumption

theorem gap {a b : Mask} (lt : a.step < b.step) : 2*a.step ≤ b.step := by
  cases a <;> cases b <;> simp [step] at *

theorem strict {a b : Mask} (ok : a ≠ reject) (same : a.key = b.key)
    (lt : a.step < b.step) :
    ∃ p, a.Allows p ∧ ¬ b.Allows p := by
  have small := (live ok).1
  have large := gap lt
  have cap := width b
  let q : Parameter := ⟨a.key+a.step,by omega⟩
  refine ⟨q,⟨ok,?_⟩,?_⟩
  · change (a.key+a.step)%a.step = a.key
    rw [Nat.add_mod_right,Nat.mod_eq_of_lt small]
  · intro yes
    have eq := yes.2
    change (a.key+a.step)%b.step = b.key at eq
    rw [Nat.mod_eq_of_lt (by omega)] at eq
    omega

theorem ext {a b : Mask} (agree : ∀ p, a.Allows p ↔ b.Allows p) : a = b := by
  by_cases no : a = reject
  · by_cases noB : b = reject
    · exact no.trans noB.symm
    exact (((agree _).mpr (accepts noB)).1 no).elim
  have hit := (agree _).mp (accepts no)
  have front : b.key ≤ a.key := minimal hit
  have back : a.key ≤ b.key := minimal ((agree _).mpr (accepts hit.1))
  have same := Nat.le_antisymm back front
  apply decode _ same
  rcases Nat.lt_trichotomy a.step b.step with smaller|equal|larger
  · obtain ⟨p,ok,miss⟩ := strict no same smaller
    exact (miss ((agree p).mp ok)).elim
  · exact equal
  · obtain ⟨p,ok,miss⟩ := strict hit.1 same.symm larger
    exact (miss ((agree p).mpr ok)).elim

end Mask

end RCompress.Brotli.Scalars
