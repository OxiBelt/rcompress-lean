import RCompress.Formats.Zstd.Templates.Schedule.Robust.NestedLoss
import RCompress.Formats.Zstd.Templates.Schedule.ScheduleOracle

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

namespace Nested

def prefixJobs := jobs [both,right]

theorem fork :
    value (some 239) prefixJobs = 68 ∧
    value (some 239) (prefixJobs++[job left]) = 95 ∧
    value (some 239) (prefixJobs++[job right]) = 95 ∧
    endAt (some 239) prefixJobs = some 238 ∧
    endAt (endAt (some 239) [job both]) [job right] = some 239 := by
  simp only [endAt,value,decisionAt,(correct _).2.2,prefixJobs,jobs,List.map_cons,List.map_nil,
    fees.1,fees.2.2.1,fees.2.2.2]
  decide +kernel

theorem cold (s : State) (ne : s ≠ some 239) : 41 ≤ value s [job left] := by
  have h : value s [job left] ∈ costs s [job left] := (agrees _ _).1
  simp [costs,fees.1,charge,ne,show Reduction.bound 239 = 14 by decide] at h
  rw [fees.1]
  omega

/-- Every committed route faces a physical one-block suffix
    extracting the full fourteen-byte penalty or worse. -/
theorem conflict {ms : List Mark} {n : Nat}
    (run : Route (some 239) prefixJobs ms n) :
    ∃ x ∈ [left,right], value (some 239) (prefixJobs++[job x])+14 ≤
      n+value (exitState (some 239) ms) [job x] := by
  have floor := (optimalAt _ _).2 _ _ run
  rw [fork.1] at floor
  by_cases eq : exitState (some 239) ms = some 239
  · refine ⟨right,by simp,?_⟩
    rw [eq,fork.2.2.1,show value (some 239) [job right] = 41 by
      rw [value,(correct _).2.2,fees.2.2.2];decide +kernel]
    omega
  · refine ⟨left,by simp,?_⟩
    have := cold _ eq
    rw [fork.2.1]
    omega

end Nested

end Robust

end RCompress.Zstd.Templates.Schedule
