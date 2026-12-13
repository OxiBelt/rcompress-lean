import RCompress.Spec.FlatGrammar

namespace RCompress.Brotli.Run.Collapse
open Wire PrefixCode

/-- Effective main width of a stream with a single command symbol. -/
def value (s : Nat) := if s < 16 then s else if s = 16 then 8 else 0
def flat (d : Nat) := List.replicate (2^d) d

variable {r t : Repetition} {ops : List Op} {ws : List Nat} {d s : Nat} {c : Code}

theorem homogeneous (run : Expands r ops ws t) (on : Supported (.single s) ops)
    (first : s = 16 → r.nonzero = 8) : ws = List.replicate ws.length (value s) := by
  induction run with
  | nil => rfl
  | @cons r t a ops ws _ _ _ ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp on
    have same : s = a.symbol := one
    have matchWidth : (a.effect r).width = value s := by
      simp only [value,Op.effect,extend,← same]
      split <;> simp only
      split
      next h => exact first h
      next => rfl
    have next : s = 16 → (a.effect r).next.nonzero = 8 := by
      intro eq
      simp [Op.effect,extend,← same,eq,first eq]
    rw [List.length_append,List.length_replicate,matchWidth,← List.replicate_append_replicate]
    exact congrArg (_ ++ ·) (ih rest next)

theorem flat_mass (pos : 0 < d) (low : d ≤ 15) :
    2^d*cost 15 d = 32768 := by
  rw [cost,ite_eq_right (Nat.ne_of_gt pos),← Nat.pow_add,Nat.add_sub_of_le low]

theorem count (run : Expands {} ops ws t) (on : Supported (.single s) ops)
    (built : complete 15 ws = some c) :
    0 < s ∧ s ≤ 16 ∧ ws = flat (value s) := by
  have shape := homogeneous run on (fun _ => rfl)
  obtain ⟨fit,full,_⟩ := complete_inv built
  have amount : mass 15 ws = 32768 := (mass_eq fit.2).trans full
  conv at amount => lhs;arg 2;rw [shape]
  simp only [mass,List.map_replicate,List.sum_replicate_nat] at amount
  have nonzero : value s ≠ 0 := by
    intro h
    simp [cost,h] at amount
  have valid : 0 < s ∧ s ≤ 16 ∧ 0 < value s ∧ value s ≤ 15 := by
    by_cases h : s < 16
    · simp [value,h] at nonzero ⊢;omega
    · by_cases eq : s = 16
      · subst s;decide
      · simp [value,h,eq] at nonzero
  obtain ⟨pos,hi,live,le⟩ := valid
  have grow : 0 < cost 15 (value s) := by
    rw [cost,ite_eq_right nonzero];exact Nat.two_pow_pos _
  have size := Nat.eq_of_mul_eq_mul_right grow (amount.trans (flat_mass live le).symm)
  rw [size] at shape
  exact ⟨pos,hi,shape⟩

end RCompress.Brotli.Run.Collapse
