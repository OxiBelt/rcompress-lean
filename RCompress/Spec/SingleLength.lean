import RCompress.Prefix.FilledBid

namespace RCompress.PrefixCode.Bid.Repair
open Dual

structure Move where
  position : Nat
  depth : Nat
  fee : Nat
  deriving Repr,BEq,DecidableEq

def Move.next (m : Move) := {m with position := m.position+1}
def Move.apply (m : Move) (ls : List Nat) := ls.set m.position m.depth

/-- Exactly one longer depth, charging the extra bits on that symbol.
    The candidate must release at least the required mass h. -/
inductive Single (b h : Nat) : List Nat → List Nat → Move → Prop where
  | now {fs ls : List Nat} {f d e : Nat} :
    d < e → e ≤ b → slots b e + h ≤ slots b d →
    Single b h (f::fs) (d::ls) ⟨0,e,f*(e-d)⟩
  | skip {fs ls : List Nat} {m : Move} (f d : Nat) : Single b h fs ls m →
    Single b h (f::fs) (d::ls) m.next

variable {b h : Nat} {fs ls : List Nat} {m : Move}

theorem properties (edit : Single b h fs ls m) :
    m.position < ls.length ∧ (m.apply ls).length = ls.length ∧
      PM.pathCost fs (m.apply ls) = PM.pathCost fs ls + m.fee ∧
      PM.area b (m.apply ls) + h ≤ PM.area b ls := by
  induction edit with
  | @now fs ls f d e lo hi space =>
    simp only [Move.apply,List.length_cons,List.set_cons_zero,PM.path_cons,PM.area_cons]
    have eq : f*e = f*d + f*(e-d) := by rw [← Nat.mul_add,Nat.add_sub_of_le (Nat.le_of_lt lo)]
    unfold slots at space
    simp only [true_and]
    omega
  | skip _ _ _ ih =>
    simp only [Move.apply,Move.next,List.set_cons_succ,List.length_cons,PM.path_cons,PM.area_cons] at *
    omega

theorem positive (edit : Single b h fs ls m) (low : ∀ d ∈ ls, 0 < d ∧ d ≤ b) :
    ∀ d ∈ m.apply ls, 0 < d ∧ d ≤ b := by
  induction edit with
  | now bigger fit _ =>
    exact List.forall_mem_cons.mpr ⟨⟨Nat.lt_of_le_of_lt (Nat.zero_le _) bigger,fit⟩,(List.forall_mem_cons.mp low).2⟩
  | skip _ _ _ ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp low
    exact List.forall_mem_cons.mpr ⟨first,ih rest⟩

end RCompress.PrefixCode.Bid.Repair
