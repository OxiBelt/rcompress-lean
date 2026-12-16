import RCompress.Algorithms.Waves.PreferenceKey

namespace RCompress.LZ.Wave.Preference
variable {α : Type} (g : Preference α)

abbrev Ticket (α : Type) := α × Nat

def tagged : Preference (Ticket α) where
  le x y := g.le x.1 y.1
  dec x y := g.dec x.1 y.1
  refl _ := g.refl _
  trans := fun a b => g.trans a b

def Key.tag {g : Preference α} (k : Key g) : Key g.tagged where
  code x := k.code x.1
  compatible := k.compatible

theorem put_map (x : Ticket α) (xs : List (Ticket α)) :
    (g.tagged.put x xs).map Prod.fst = g.put x.1 (xs.map Prod.fst) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [put,List.map_cons,put]
    have eq (a b : Ticket α) : g.tagged.test a b = g.test a.1 b.1 := rfl
    rw [eq,eq]
    split
    · rfl
    · split
      · exact ih
      · rw [List.map_cons,ih]

theorem prune_map (xs : List (Ticket α)) :
    (g.tagged.prune xs).map Prod.fst = g.prune (xs.map Prod.fst) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (g.tagged.put x (g.tagged.prune xs)).map Prod.fst = _
    rw [put_map,ih,List.map_cons]
    rfl

theorem indexed (xs : List α) : (g.tagged.prune xs.zipIdx).map Prod.fst = g.prune xs := by
  rw [prune_map,List.zipIdx_map_fst]

theorem input {x y : Ticket α} {xs : List α} (a : x ∈ xs.zipIdx) (b : y ∈ xs.zipIdx)
    (same : x.2 = y.2) : x = y := by
  have left := List.mem_zipIdx_iff_getElem?.mp a
  rw [same,List.mem_zipIdx_iff_getElem?.mp b] at left
  exact Prod.ext (Option.some.inj left).symm same

theorem ordinal {xs : List α} (x : Ticket α) (hit : x ∈ xs.zipIdx) :
    x.2 < xs.length :=
  (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hit)).choose

end RCompress.LZ.Wave.Preference
