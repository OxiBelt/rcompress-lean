import Std

namespace RCompress.Buckets

/-!
  One candidate per dense key. A key outside the capacity is ignored.
  Totality of coverage therefore has an explicit range premise.
-/

variable {α : Type}

structure Policy (α : Type) where
  slots : Nat
  key : α → Nat
  price : α → Nat

variable (p : Policy α)

def choose (x : α) : Option α → Option α
  | none => some x
  | some y => if p.price x < p.price y then some x else some y

def insert (a : Array (Option α)) (x : α) := a.modify (p.key x) (choose p x)

def compact (xs : List α) : List α :=
  (xs.foldl (insert p) (Array.replicate p.slots none)).toList.filterMap id

def Dominates (x y : α) := p.key x = p.key y ∧ p.price x ≤ p.price y

variable {a : Array (Option α)} {xs : List α} {x y : α}

theorem keep (x : α) {k : Nat} (hit : a[k]? = some (some y)) (valid : p.key y = k) :
    ∃ z, (insert p a x)[k]? = some (some z) ∧ Dominates p z y := by
  rw [insert,Array.getElem?_modify,hit]
  split
  next eq =>
    simp only [Option.map_some,choose]
    split
    · exact ⟨_,rfl,eq.trans valid.symm,by omega⟩
    · exact ⟨_,rfl,rfl,Nat.le_refl _⟩
  · exact ⟨_,rfl,rfl,Nat.le_refl _⟩

theorem survive (xs : List α) (hit : a[p.key y]? = some (some y)) :
    ∃ z, (xs.foldl (insert p) a)[p.key y]? = some (some z) ∧ Dominates p z y := by
  induction xs generalizing a y with
  | nil => exact ⟨_,hit,rfl,Nat.le_refl _⟩
  | cons x xs ih =>
    obtain ⟨q,entry,eq,le⟩ := keep p x hit rfl
    rw [← eq] at entry
    obtain ⟨z,got,e,cost⟩ := ih entry
    rw [eq] at got
    exact ⟨z,got,e.trans eq,Nat.le_trans cost le⟩

theorem select (mem : y ∈ xs) (range : p.key y < a.size)
    (inv : ∀ i z, a[i]? = some (some z) → p.key z = i) :
    ∃ z, (xs.foldl (insert p) a)[p.key y]? = some (some z) ∧ Dominates p z y := by
  induction xs generalizing a with
  | nil => contradiction
  | cons x xs ih =>
    have correct : ∀ i z, (insert p a x)[i]? = some (some z) → p.key z = i := by
      intro i z
      rw [insert,Array.getElem?_modify]
      split
      next eq =>
        cases atI : a[i]? with
        | none => simp
        | some v =>
          cases v with
          | none => simp [choose];rintro rfl;exact eq
          | some v =>
            have ok := inv _ _ atI
            simp only [Option.map_some,choose]
            split <;> intro hit <;> cases hit <;> assumption
      · exact inv i z
    rw [List.foldl_cons]
    rcases List.mem_cons.mp mem with rfl|tail
    · have step : ∃ q, (insert p a y)[p.key y]? = some (some q) ∧ p.price q ≤ p.price y := by
        rw [insert,Array.getElem?_modify,ite_eq_left rfl,Array.getElem?_eq_getElem range]
        cases a[p.key y] <;> simp only [Option.map_some,choose]
        · exact ⟨_,rfl,Nat.le_refl _⟩
        split <;> exact ⟨_,rfl,by omega⟩
      obtain ⟨q,got,le⟩ := step
      have eq := correct _ _ got
      rw [← eq] at got
      obtain ⟨z,hit,k,lower⟩ := survive p xs got
      rw [eq] at hit
      exact ⟨_,hit,k.trans eq,Nat.le_trans lower le⟩
    · exact ih tail (by simpa [insert]) correct

theorem covers (mem : y ∈ xs) (range : p.key y < p.slots) :
    ∃ x ∈ compact p xs, Dominates p x y := by
  obtain ⟨z,hit,dom⟩ := select p (a := Array.replicate p.slots none) mem
    (by simpa) (by intro i z;rw [Array.getElem?_replicate];split <;> simp)
  exact ⟨z,List.mem_filterMap.mpr ⟨some z,by simpa using Array.mem_of_getElem? hit,rfl⟩,dom⟩

theorem original (a : Array (Option α)) (xs : List α)
    (mem : some y ∈ xs.foldl (insert p) a) : y ∈ xs ∨ some y ∈ a := by
  induction xs generalizing a with
  | nil => exact .inr mem
  | cons x xs ih =>
    rcases ih _ mem with tail|found
    · exact .inl (List.mem_cons_of_mem _ tail)
    obtain ⟨k,hit⟩ := Array.mem_iff_getElem?.mp found
    rw [insert,Array.getElem?_modify] at hit
    split at hit
    · obtain ⟨entry,prior,done⟩ := Option.map_eq_some_iff.mp hit
      cases entry with
      | none => cases done;exact .inl List.mem_cons_self
      | some z =>
        rw [choose] at done
        split at done
        · cases done;exact .inl List.mem_cons_self
        · cases done;exact .inr (Array.mem_of_getElem? prior)
    · exact .inr (Array.mem_of_getElem? hit)

theorem subset (xs : List α) : compact p xs ⊆ xs := by
  intro y mem
  obtain ⟨entry,seen,same⟩ := List.mem_filterMap.mp mem
  change entry = some y at same
  subst entry
  simp only [Array.mem_toList_iff] at seen
  exact (original p (Array.replicate p.slots none) xs seen).resolve_right (by simp)

theorem bound (xs : List α) : (compact p xs).length ≤ p.slots := by
  have fixed (a : Array (Option α)) (ys : List α) :
      (ys.foldl (insert p) a).size = a.size := by
    induction ys generalizing a with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons,ih,insert,Array.size_modify]
  apply Nat.le_trans (List.length_filterMap_le ..)
  rw [Array.length_toList,fixed,Array.size_replicate];exact Nat.le_refl _

end RCompress.Buckets
