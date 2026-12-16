import RCompress.Algorithms.Waves.PreferenceGrouping

namespace RCompress.LZ.Wave.Preference.Key
variable {α : Type} {g : Preference α} (k : Key g)

def pairs (xs : List α) :=
  (xs.map fun x => (k.slice (k.code x) xs).length-1).sum

def inspections (xs : List α) :=
  let table := k.bins xs
  (xs.map fun x => (read table (k.code x)).length).sum

theorem rises (x : α) (xs ys : List α) (part : ys ⊆ xs) :
    (ys.map fun y => (k.slice (k.code y) (x::xs)).length-1).sum =
      (ys.map fun y => (k.slice (k.code y) xs).length-1).sum + (k.slice (k.code x) ys).length := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have eq := ih (fun _ h => part (List.mem_cons_of_mem _ h))
    have pos := List.length_pos_iff.mpr (List.ne_nil_of_mem
      ((k.mem (i := k.code y)).mpr ⟨part List.mem_cons_self,rfl⟩))
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,eq,k.slice_cons,
      k.slice_cons]
    by_cases same : k.code x = k.code y
    · rw [ite_eq_left same,ite_eq_left same.symm,List.length_cons,List.length_cons]
      omega
    · rw [ite_eq_right same,ite_eq_right (Ne.symm same)]
      omega

theorem pairs_cons (x : α) (xs : List α) :
    k.pairs (x::xs) = k.pairs xs + 2*(k.slice (k.code x) xs).length := by
  rw [pairs,pairs,List.map_cons,List.sum_cons,k.rises x xs xs (fun _ h => h),
    k.slice_cons,ite_eq_left rfl,List.length_cons]
  omega

theorem local_bound (xs : List α) : (k.meter xs).2 ≤ k.pairs xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have le := g.per_element x (k.slice (k.code x) (g.prune xs))
    rw [k.restrict] at le
    have h := g.length (k.slice (k.code x) xs)
    rw [recurrence,k.restrict,pairs_cons]
    omega

def Limited (xs : List α) (m : Nat) := ∀ i, (k.slice i xs).length ≤ m

theorem limits {xs : List α} {m : Nat} (ok : k.Limited xs m) :
    (k.meter xs).2 ≤ xs.length*(m-1) ∧ k.inspections xs ≤ xs.length*m := by
  have bound (ys : List α) :
      (ys.map fun y => (k.slice (k.code y) xs).length-1).sum ≤ ys.length*(m-1) ∧
      (ys.map fun y => (read (k.bins xs) (k.code y)).length).sum ≤ ys.length*m := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have h := ok (k.code y)
      have h' := k.occupants xs (k.code y)
      omega
  have all := bound xs
  exact ⟨Nat.le_trans (k.local_bound xs) all.1,all.2⟩

end RCompress.LZ.Wave.Preference.Key
