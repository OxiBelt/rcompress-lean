import RCompress.Formats.Deflate.Probe
import RCompress.Cost.JointHeader

namespace RCompress.Deflate.Describe.Refit
open RCompress.Deflate.Dynamic

variable {x : Proposal} {b : Books}

theorem quote_bound (valid : Valid b x) :
    x.route.price ≤ 14*(Joint.input b).length := by
  obtain ⟨shape,plan,exact⟩ := structure_of valid
  have small := (Joint.capacity shape.high shape.bound).2
  have below (s : Nat) : Joint.Raw x.info.fields s ≤ 7 := by
    rw [Joint.Raw,PrefixCode.width]
    cases hit : (scatter x.info.fields)[s]? with
    | none => exact Nat.zero_le _
    | some w => exact Nat.le_of_lt_succ (small w (List.mem_of_getElem? hit))
  have maxPrice (r : Run) : charge (Joint.Raw x.info.fields) r ≤ 14 := by
    have := below r.symbol
    rw [charge,countBits]
    repeat' first | omega | split
  rw [exact]
  exact Nat.le_trans (map_total _ _ _ (fun r _ => maxPrice r)) (Nat.mul_le_mul_left _ plan.length)

theorem initial_bound (count : CountsOK b) (valid : Valid b x) : x.length ≤ 4523 := by
  have := quote_bound valid
  have := (structure_of valid).1.high
  have := Joint.total_widths count
  rw [Proposal.length]
  omega

theorem stopped (count : CountsOK b) (legal : Legal .complete b.literals b.distances)
    (valid : Valid b x) :
    (step b (iterate b x 4523)).length = (iterate b x 4523).length :=
  (improves count legal valid 4523).2.2 (initial_bound count valid)

end RCompress.Deflate.Describe.Refit
