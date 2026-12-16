import RCompress.Formats.Zstd.Templates.Schedule.Robust.HorizonCurves

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

/-- A minimum-price prefix with no exposed benefit at another exit
    can neither lose to a future rival nor be improved locally. -/
theorem perfect {s : State} {js : List Job} {ms : List Mark} {u : Origin}
    (path : Route s js ms (value s js)) (ending : exitState s ms = some u)
    (alone : ∀ t, t ≠ some u → benefit s js t = 0) (b : Nat) :
    let q := withLimit s js b
    q.cost = value s js ∧ q.risk = 0 ∧ exitState s q.marks = some u := by
  have cert : Within s js ms (value s js) 0 := by
    rw [← estimate_iff]
    refine ⟨Nat.le_refl _,?_⟩
    intro t e
    rw [ending] at e
    rw [alone t (Ne.symm e)]
    exact Nat.le_refl _
  let q := withLimit s js b
  have policy : Restricted s js b q := capped s js b
  have no : q.risk = 0 :=
    Nat.eq_zero_of_le_zero (policy.best _ _ _ path (Nat.le_add_right _ _) cert)
  have lo := (optimalAt s js).2 _ _ policy.run
  have price : q.cost = value s js := by
    have cap := (estimate_iff.mpr policy.future).1
    omega
  have bound := benefitBound path
  rw [ending] at bound
  have pos : 5 ≤ credit (some u) := (classValue (some u)).2.1.resolve_left
    (fun e => by cases (classValue (some u)).1.mp e)
  refine ⟨price,no,?_⟩
  apply Classical.byContradiction
  intro ne
  have contra := (estimate_iff.mpr policy.future).2 (some u) ne
  omega

theorem sole {s : State} {js : List Job} {u : Origin}
    (old : s = none ∨ s = some u)
    (activeOnly : ∀ j ∈ js, ∀ a ∈ active j, a = u) :
    ∀ t, t ≠ some u → benefit s js t = 0 := by
  rintro (_|a) ne
  · exact noBenefit _ _
  · apply zeroOutside
    intro hit
    rcases List.mem_cons.mp hit with eq|used
    · rcases old with rfl|rfl
      · contradiction
      · exact ne eq
    obtain ⟨b,whereAt,eq⟩ := List.mem_map.mp used
    obtain ⟨j,member,support⟩ := List.mem_flatMap.mp whereAt
    exact ne (eq.symm.trans (congrArg some (activeOnly _ member _ support)))

end Robust

end RCompress.Zstd.Templates.Schedule
