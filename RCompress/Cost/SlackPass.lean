import RCompress.Algorithms.FillSlack

namespace RCompress.PrefixCode.Bid
open Dual

structure Pass (b : Nat) (xs ls : List Nat) (room : Nat) (v : Assignment) : Prop where
  size : v.depths.length = xs.length
  legal : ∀ d ∈ v.depths, 0 < d ∧ d ≤ b
  consumed : PM.area b v.depths + v.gap = PM.area b ls + room
  limit : v.gap ≤ room
  tight : ∀ d ∈ v.depths, 1 < d → v.gap < slots b d
  cheaper : PM.pathCost xs v.depths ≤ PM.pathCost xs ls
  equal : PM.pathCost xs v.depths = PM.pathCost xs ls → v.gap = room

variable {b : Nat} {xs ls : List Nat}

theorem result (valid : Positive xs) (size : ls.length = xs.length)
    (small : ∀ d ∈ ls, 0 < d ∧ d ≤ b) (room : Nat) :
    Pass b xs ls room (fill b ls room) := by
  induction xs generalizing ls room with
  | nil =>
    have empty : ls = [] := List.length_eq_zero_iff.mp size
    subst ls
    exact ⟨rfl,by simp [fill],rfl,Nat.le_refl _,by simp [fill],Nat.le_refl _,fun _ => rfl⟩
  | cons f fs ih =>
    cases ls with
    | nil => contradiction
    | cons d ds =>
      obtain ⟨pos,more⟩ := List.forall_mem_cons.mp valid
      obtain ⟨⟨live,cap⟩,remaining⟩ := List.forall_mem_cons.mp small
      have p := ih more (Nat.succ.inj size) remaining (left b d room)
      have enough := reduced live b room
      have locked := Nat.le_trans p.limit enough
      have amount := residual b d room
      have steps := shorten live b room
      have low := Nat.mul_le_mul_left f steps.2
      rw [fill]
      refine ⟨congrArg Nat.succ p.size,List.forall_mem_cons.mpr
        ⟨⟨steps.1,Nat.le_trans steps.2 cap⟩,p.legal⟩,?_,locked,?_,?_,?_⟩
      · have total := p.consumed
        simp only [PM.area_cons]
        unfold slots at amount;omega
      · refine List.forall_mem_cons.mpr ⟨?_,p.tight⟩
        exact fun deep => Nat.lt_of_le_of_lt p.limit (cannot deep)
      · exact Nat.add_le_add low p.cheaper
      · intro eq
        simp only [PM.path_cons] at eq
        have tail := p.cheaper
        have same : fillOne b d room = d := Nat.eq_of_mul_eq_mul_left pos (by omega)
        have all := p.equal (by omega)
        rw [same] at amount
        exact all.trans (by omega)

end RCompress.PrefixCode.Bid
