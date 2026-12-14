import RCompress.Algorithms.GainThreshold

namespace RCompress.Marginal
open Deflate.Splice.EditBudget (spectrum)

def Bins.surplus (s : Bins) (t : Nat) :=
  s.nine*(9-t)+s.eight*(8-t)+s.seven*(7-t)+s.four*(4-t)+s.two*(2-t)+s.one*(1-t)

def Bins.query (s : Bins) (k : Nat) :=
  let q := s.cut k
  q.fee*k + s.surplus q.fee

variable {xs ys : List Nat}

theorem surplus_eq (ok : Domain xs) (t : Nat) :
    (totals xs).surplus t = surplus t xs := by
  induction xs with
  | nil => simp [totals,Bins.surplus,surplus]
  | cons x xs ih =>
    obtain ⟨g,tail⟩ := List.forall_mem_cons.mp ok
    have eq := ih tail
    simp [spectrum] at g
    rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [totals,Bins.surplus,surplus,Nat.succ_mul] at eq ⊢ <;> omega

theorem query_eq (ok : Domain xs) (k : Nat) :
    (train xs).query k = optimum xs k := by
  rw [(minimum ok k).1,Bins.query,dual,train_eq ok,surplus_eq ok]

theorem atThreshold (ok : Domain xs) (t : Nat) :
    optimum xs (above t xs) = dual t (above t xs) xs := by
  have live : Valid t (above t xs) xs := ⟨Nat.le_refl _,fun _ => Nat.le_add_right ..⟩
  obtain ⟨sub,bound,_,price,_⟩ := solved live
  exact Nat.le_antisymm ((minimum ok _).2 t)
    ((optimal ok _).2.2.2 _ ⟨_,sub,bound,price⟩)

theorem compare (a : Domain xs) (b : Domain ys) (eq : ∀ k, optimum xs k = optimum ys k)
    (t : Nat) : surplus t xs ≤ surplus t ys := by
  have lower := (minimum b (above t xs)).2 t
  rw [← eq,atThreshold a] at lower
  exact Nat.le_of_add_le_add_left lower

/-- Retain exactly the statistic recoverable from all value queries.
    Order and zero-gain entries are not observable here. -/
theorem exact (a : Domain xs) (b : Domain ys) :
    train xs = train ys ↔ ∀ k, optimum xs k = optimum ys k := by
  constructor
  · intro same k
    rw [← query_eq a,← query_eq b,same]
  intro eq
  have excess (t : Nat) :=
    Nat.le_antisymm (compare a b eq t) (compare b a (fun k => (eq k).symm) t)
  have same (t : Nat) : above t xs = above t ys := by
    have h := more xs t
    rw [excess,excess] at h
    exact (Nat.add_left_cancel (h.symm.trans (more ys t)))
  have values (t : Nat) : xs.count (t+1) = ys.count (t+1) := by
    have h := equal xs t
    rw [same,same] at h
    exact Nat.add_left_cancel (h.symm.trans (equal ys t))
  rw [train_eq a,train_eq b,totals,totals]
  rw [values 8,values 7,values 6,values 3,values 1,values 0]

end RCompress.Marginal
