import RCompress.Formats.Brotli.Snapshots.Order.AdditiveObjective

namespace RCompress.Brotli.Snapshots.OrderDP

def prior (xs : List Nat) (available : xs ≠ []) (prev : Nat → Cell) :=
  xs.maxOn (fun i => (prev i).total) available

/-- All choices in a cell have the same final prefix reward. -/
def extend (bonus : Nat) (xs : List Nat) (prev : Nat → Cell) : Cell :=
  if h : xs = [] then ⟨0,[]⟩
  else
    let i := prior xs h prev
    let old := prev i
    ⟨bonus+old.total,i::old.rev⟩

theorem assigned {gain : Reward} {xs : List Nat} {prev : Nat → Cell}
    (ok : ∀ i ∈ xs, Best gain (xs.erase i) (prev i)) {i : Nat} (hit : i ∈ xs) :
    (i::(prev i).rev).Perm xs ∧
    gain (key xs) + (prev i).total = score gain (i::(prev i).rev) := by
  have h := ok _ hit
  have order := (List.Perm.cons i h.1).trans (List.perm_cons_erase hit).symm
  exact ⟨order,by rw [score,respects order,h.2.1]⟩

theorem predecessor {gain : Reward} {xs : List Nat} {prev : Nat → Cell}
    (ok : ∀ i ∈ xs, Best gain (xs.erase i) (prev i)) {i : Nat} {is : List Nat}
    (perm : (i::is).Perm xs) :
    score gain (i::is) ≤ gain (key xs) + (prev i).total := by
  have mem := perm.mem_iff.mp List.mem_cons_self
  have rest := (perm.trans (List.perm_cons_erase mem)).cons_inv
  rw [score,respects perm]
  exact Nat.add_le_add_left ((ok i mem).2.2 _ rest) _

theorem step {gain : Reward} {xs : List Nat} {prev : Nat → Cell}
    (ok : ∀ i ∈ xs, Best gain (xs.erase i) (prev i)) :
    Best gain xs (extend (gain (key xs)) xs prev) := by
  rw [extend]
  split
  next empty => subst xs;exact emptyBest _
  next some =>
    let i := prior xs some prev
    have hit : i ∈ xs := List.maxOn_mem
    obtain ⟨p,eq⟩ := assigned ok hit
    refine ⟨p,eq,?_⟩
    intro ys perm
    cases ys with
    | nil => exact False.elim (some (List.perm_nil.mp perm.symm))
    | cons j js =>
      have mem := perm.mem_iff.mp List.mem_cons_self
      have le : (prev j).total ≤ (prev i).total :=
        List.le_apply_maxOn_of_mem (f := fun z => (prev z).total) mem
      exact Nat.le_trans (predecessor ok perm) (Nat.add_le_add_left le _)

end RCompress.Brotli.Snapshots.OrderDP
