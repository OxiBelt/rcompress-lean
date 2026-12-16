import RCompress.Algorithms.Waves.PreferenceTicket

namespace RCompress.LZ.Wave.Preference
variable {α : Type} (g : Preference α)

theorem put_order (x : α) (xs : List α) : (g.put x xs).Sublist (xs++[x]) := by
  induction xs with
  | nil => exact List.Sublist.refl _
  | cons y ys ih =>
    rw [put]
    split
    · exact List.sublist_append_left ..
    · split
      · exact .cons _ ih
      · exact .cons_cons _ ih

theorem scan_order (xs : List α) : (g.prune xs).Sublist xs.reverse := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    rw [List.reverse_cons]
    exact (g.put_order _ _).trans (ih.append_right _)

namespace Key
variable {g : Preference α} (k : Key g)

theorem restrict (i : UInt64) (xs : List α) :
    k.slice i (g.prune xs) = g.prune (k.slice i xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change k.slice i (g.put x (g.prune xs)) = _
    rw [k.put,ih,k.slice_cons]
    split <;> rfl

theorem lookup (xs : List α) (x : α) :
    x ∈ g.prune (k.slice (k.code x) xs) ↔ x ∈ g.prune xs := by
  rw [← k.restrict,k.mem]
  exact and_iff_left rfl

theorem ordered (xs : List α) (i : UInt64) :
    (g.prune (k.slice i xs)).Sublist (k.slice i xs.reverse) := by
  rw [← k.restrict]
  exact (g.scan_order xs).filter _

end Key
end RCompress.LZ.Wave.Preference
