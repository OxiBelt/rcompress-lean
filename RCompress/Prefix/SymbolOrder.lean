import RCompress.Prefix.Complete

namespace RCompress.PrefixCode.PM

def byKey {α : Type} (f : α → Nat) (xs : List α) :=
  xs.mergeSort fun i j => decide (f i ≤ f j)

theorem byKey_perm {α : Type} (f : α → Nat) (xs : List α) :
    (byKey f xs).Perm xs := List.mergeSort_perm ..

theorem byKey_sorted {α : Type} (f : α → Nat) (xs : List α) :
    Sorted ((byKey f xs).map f) := by
  rw [Sorted,List.pairwise_map]
  have order : ∀ x y z, decide (f x ≤ f y) = true → decide (f y ≤ f z) = true →
      decide (f x ≤ f z) = true := by simp;intros;omega
  have total : ∀ x y, (decide (f x ≤ f y) || decide (f y ≤ f x)) = true := by simp;intros;omega
  exact List.Pairwise.imp (fun h => of_decide_eq_true h) (List.pairwise_mergeSort order total xs)

def atIndex (table : Array Nat) (i : Nat) := table[i]?.getD 0

def permute (xs ids : List Nat) := ids.map (atIndex xs.toArray)

def order (weights : Prices) := byKey (atIndex weights.toArray) (List.range weights.length)

def restore (ids ls : List Nat) := (byKey Prod.fst (ids.zip ls)).map Prod.snd

variable {xs ys ids ls : List Nat} {n b : Nat}

theorem identity (xs : List Nat) : permute xs (List.range xs.length) = xs := by
  apply List.ext_getElem
  · simp [permute]
  intro i _ h
  simp [permute,atIndex,List.getElem?_eq_getElem h]

theorem permute_perm (perm : ids.Perm (List.range xs.length)) :
    (permute xs ids).Perm xs := by
  have p := perm.map (atIndex xs.toArray)
  rw [show (List.range xs.length).map (atIndex xs.toArray) = xs from identity xs] at p
  exact p

theorem permute_size (perm : ids.Perm (List.range n)) : (permute xs ids).length = n := by
  simp [permute,perm.length_eq]

theorem restore_perm (le : ids.length = ls.length) : (restore ids ls).Perm ls := by
  have p := (byKey_perm Prod.fst (ids.zip ls)).map Prod.snd
  rw [List.map_snd_zip (Nat.le_of_eq le.symm)] at p
  exact p

theorem order_restored (perm : ids.Perm (List.range n)) (size : ids.length = ls.length) :
    (byKey Prod.fst (ids.zip ls)).map Prod.fst = List.range n := by
  have p := (byKey_perm Prod.fst (ids.zip ls)).map Prod.fst
  rw [List.map_fst_zip (Nat.le_of_eq size)] at p
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm)
    (byKey_sorted ..) List.pairwise_le_range (p.trans perm)

theorem charge (ps : List (Nat × Nat)) (xs : List Nat) :
    pathCost (permute xs (ps.map Prod.fst)) (ps.map Prod.snd) =
    (ps.map (fun p => atIndex xs.toArray p.1 * p.2)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,permute,path_cons] at ih ⊢
    rw [ih]

theorem restore_cost (perm : ids.Perm (List.range xs.length)) (size : ids.length = ls.length) :
    pathCost xs (restore ids ls) = pathCost (permute xs ids) ls := by
  let ps := ids.zip ls
  have left := charge (byKey Prod.fst ps) xs
  rw [order_restored perm size,identity] at left
  have right := charge (ids.zip ls) xs
  rw [List.map_fst_zip (Nat.le_of_eq size),List.map_snd_zip (Nat.le_of_eq size.symm)] at right
  exact left.trans (((byKey_perm Prod.fst ps).map _).sum_nat.trans right.symm)

theorem permute_cost (perm : ids.Perm (List.range xs.length)) (len : ls.length = xs.length) :
    pathCost (permute xs ids) (permute ls ids) = pathCost xs ls := by
  have both (is : List Nat) :
      pathCost (permute xs is) (permute ls is) =
      (is.map (fun i => atIndex xs.toArray i * atIndex ls.toArray i)).sum := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons,List.sum_cons,permute,path_cons] at ih ⊢
      rw [ih]
  have moving := both (List.range xs.length)
  rw [identity,show permute ls (List.range xs.length) = ls by rw [← len,identity]] at moving
  exact (both ids).trans ((perm.map _).sum_nat.trans moving.symm)

theorem area_perm (p : xs.Perm ys) (b : Nat) : area b xs = area b ys :=
  (p.map (fun k => 2^(b-k))).sum_nat

theorem Kraft.permute (ok : Kraft n b xs) (p : ys.Perm xs) : Kraft n b ys :=
  ⟨p.length_eq.trans ok.size,fun _ h => ok.depth _ (p.mem_iff.mp h),
    (area_perm p b).symm ▸ ok.space⟩

end RCompress.PrefixCode.PM
