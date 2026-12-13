import RCompress.Cost.LiveBounds

namespace RCompress.Deflate.Live
open RCompress.Deflate.Dynamic Wire

variable {m : Metadata} {v : Option Nat} {w n : Nat} {bs : Bits} {xs : List Nat}
  {rule : Rule} {b : Books}

theorem command_ceiling (path : RunSpec m.alphabet v w n bs) : bs.length ≤ 7*n := by
  obtain ⟨r,valid,_,rfl,rfl⟩ := RunSpec.fields path
  have whole := (command_size valid).2
  have bound := run_bound m r.symbol
  by_cases short : r.symbol < 16
  · have extras : countBits r.symbol = 0 := by unfold countBits;repeat' first | omega | split
    rw [Run.bits,List.length_append,low_length,extras,Run.count,ite_eq_left short]
    omega
  rw [Run.count,ite_eq_right short]
  split <;> omega

theorem vector_ceiling (path : Widths m.alphabet v xs bs) :
    bs.length ≤ 7*xs.length := by
  induction path with
  | done => simp
  | step first _ ih =>
    have := command_ceiling first
    rw [List.length_append,List.length_append,List.length_replicate];omega

theorem header_budget (header : HeaderSpec rule b bs) :
    bs.length ≤ 71 + 7*(b.literals.length+b.distances.length) ∧ b.literals.length ≤ 286 := by
  cases header with
  | trees spec ll _ path _ =>
    have desc := (meta_size_bound spec).2
    have widths := vector_ceiling path
    have shape := spec.1
    unfold Metadata.valid at shape
    rw [List.length_append] at widths ⊢
    omega

/-- Upper bound for the header alone, including every transmitted
    width but excluding BFINAL and BTYPE. -/
theorem header_ceiling (header : HeaderSpec rule b bs) : bs.length ≤ 2297 := by
  have := header_budget header
  have := header.bound.2
  omega

theorem legacy_ceiling (header : HeaderSpec rule b bs) (short : b.distances.length ≤ 30) :
    bs.length ≤ 2283 := by
  have := header_budget header
  omega

end RCompress.Deflate.Live
