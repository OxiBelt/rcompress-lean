import RCompress.Algorithms.Waves.ShortcutEquivalence
import RCompress.Algorithms.Waves.WaveProfiles

namespace RCompress.LZ.Wave.Shortcut

/-- This projection is for schedule decisions only. It must never be
    substituted for the original address when gathering a byte. -/
def clip (w : Nat) : Op → Op
  | .back d => .back (min w d)
  | .byte b => .byte b

variable {w : Nat} {xs ys : List Op} {m : Mode} {menu : List Mode} {ts : List Task}

theorem direct (small : xs.length ≤ w) (i : Nat) : parent (xs.map (clip w)) i = parent xs i := by
  cases i with
  | zero => rfl
  | succ j =>
    rw [parent,parent,List.getElem?_map]
    cases h : xs[j]? with
    | none => rfl
    | some a =>
      have lt := (List.getElem?_eq_some_iff.mp h).choose
      cases a with
      | byte => rfl
      | back d =>
        change j+1-min w d = j+1-d
        omega

theorem steps (small : xs.length ≤ w) (k i : Nat) :
    ancestor (xs.map (clip w)) k i = ancestor xs k i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ancestor,ih,direct small,ancestor]

theorem oneIssue (width : m.width ≤ w) :
    Allows m (xs.map (clip w)) ↔ Allows m xs := by
  simp only [Allows,Resolved,List.length_map]
  by_cases short : xs.length ≤ m.width
  · simp only [steps (Nat.le_trans short width)]
  · simp [short]

theorem interval (same : xs.map (clip w) = ys.map (clip w)) (width : m.width ≤ w)
    (i e : Nat) : Allows m (slice xs i e) ↔ Allows m (slice ys i e) := by
  have equal : (slice xs i e).map (clip w) = (slice ys i e).map (clip w) := by
    simp only [slice,List.map_drop,List.map_take,same]
  rw [← oneIssue (xs := slice xs i e) width,equal,oneIssue width]

theorem transfer (same : xs.map (clip w) = ys.map (clip w))
    (cap : ∀ m ∈ menu, m.width ≤ w) (plan : Schedule menu xs ts) :
    Schedule menu ys ts := by
  induction plan generalizing ys with
  | nil =>
    have len := congrArg List.length same
    simp only [List.length_map,List.length_nil] at len
    rw [List.eq_nil_of_length_eq_zero len.symm]
    exact .nil
  | @issue a b m rest yes first _ ih =>
    rw [List.map_append] at same
    have len := congrArg List.length same
    simp only [List.length_append,List.length_map] at len
    have head : (ys.take a.length).map (clip w) = a.map (clip w) := by
      rw [List.map_take,← same,← List.length_map (f := clip w) (as := a),List.take_left]
    have tail : b.map (clip w) = (ys.drop a.length).map (clip w) := by
      rw [List.map_drop,← same,← List.length_map (f := clip w) (as := a),List.drop_left]
    have good : Allows m (ys.take a.length) := by
      rw [← oneIssue (cap m yes),head,oneIssue (cap m yes)]
      exact first
    have result := Schedule.issue yes good (ih tail)
    rw [List.take_append_drop,List.length_take,Nat.min_eq_left (by omega)] at result
    exact result

theorem schedules (same : xs.map (clip w) = ys.map (clip w))
    (cap : ∀ m ∈ menu, m.width ≤ w) :
    Schedule menu xs ts ↔ Schedule menu ys ts := ⟨transfer same cap,transfer same.symm cap⟩

end RCompress.LZ.Wave.Shortcut

namespace RCompress.LZ.Wave.Shortcut

variable {w : Nat} {xs ys : List Op} {m : Mode} {menu : List Mode}

theorem boundary (same : xs.map (clip w) = ys.map (clip w)) (width : m.width ≤ w)
    {e : Nat} (atE : e ≤ xs.length) : earliest xs m e = earliest ys m e := by
  have size : xs.length = ys.length := by simpa using congrArg List.length same
  have condition (i : Nat) : earliest xs m e ≤ i ∧ i < e ↔ earliest ys m e ≤ i ∧ i < e := by
    rw [← Wave.interval atE,← Wave.interval (by omega : e ≤ ys.length)]
    exact interval same width i e
  have a := capped xs m e
  have b := capped ys m e
  have := condition (earliest xs m e)
  have := condition (earliest ys m e)
  omega

theorem prices (same : xs.map (clip w) = ys.map (clip w)) (cap : ∀ m ∈ menu, m.width ≤ w)
    {α : Type} (g : Metric α) (p : α) :
    p ∈ (g.solve menu xs).map Label.price ↔ p ∈ (g.solve menu ys).map Label.price := by
  rw [g.optimal,g.optimal]
  simp only [Metric.Efficient,Metric.Attained,schedules same cap]

theorem different :
    let xs : List Op := [.back 2]
    let h : Bytes := [3,7]
    execute h xs = some [3] ∧ execute h (xs.map (clip 1)) = some [7] := by decide

end RCompress.LZ.Wave.Shortcut
