import RCompress.Algorithms.Waves.PreferenceSelect

namespace RCompress.LZ.Wave.Preference.Key
variable {α : Type} {g : Preference α} (k : Key g)

/-- Count preference calls by the sparse insertion pass.
    Hashing, allocation and ordinal tests are separate charges. -/
def meter (xs : List α) :=
  xs.foldr (fun x (acc : Bins α × Nat) =>
    (k.insert x acc.1,g.comparisons x (read acc.1 (k.code x))+acc.2)) (∅,0)

theorem stored (xs : List α) : (k.meter xs).1 = k.bins xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change k.insert x (k.meter xs).1 = _
    rw [ih];rfl

theorem skipped (x : α) (xs : List α) :
    g.comparisons x (k.slice (k.code x) xs) ≤ g.comparisons x xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    rw [slice_cons,comparisons]
    by_cases same : k.code y = k.code x
    · rw [ite_eq_left same,comparisons]
      split <;> omega
    · rw [ite_eq_right same,ite_eq_right (mt (g.yes y x).mp (k.incompatible same).1)]
      omega

theorem recurrence (x : α) (xs : List α) :
    (k.meter (x::xs)).2 = g.comparisons x (k.slice (k.code x) (g.prune xs)) + (k.meter xs).2 := by
  change g.comparisons x (read (k.meter xs).1 _) + _ = _
  rw [stored,project];rfl

theorem calls (xs : List α) : (k.meter xs).2 ≤ g.cost xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [recurrence,cost]
    exact Nat.add_le_add (k.skipped _ _) ih

theorem test_eq (x : Ticket α) (xs : List (Ticket α)) :
    g.tagged.comparisons x xs = g.comparisons x.1 (xs.map Prod.fst) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [comparisons,List.map_cons,comparisons,ih]
    rfl

theorem tagged_calls (xs : List (Ticket α)) :
    (k.tag.meter xs).2 = (k.meter (xs.map Prod.fst)).2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,recurrence,recurrence,ih,test_eq,k.tag.restrict]
    rw [prune_map]
    have eq : (k.tag.slice (k.tag.code x) xs).map Prod.fst = k.slice (k.code x.1) (xs.map Prod.fst) := by
      simp [slice,tag,List.filter_map,Function.comp_def]
    rw [eq,← restrict]

theorem measured (xs : List α) :
    (k.tag.meter xs.zipIdx).2 = (k.meter xs).2 := by
  rw [tagged_calls,List.zipIdx_map_fst]

end RCompress.LZ.Wave.Preference.Key
