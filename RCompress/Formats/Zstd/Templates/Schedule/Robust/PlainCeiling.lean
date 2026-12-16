import RCompress.Formats.Zstd.Templates.Schedule.Robust.AccumulatedRisk

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

theorem guarded (b : Nat) (s : State) (ps : Batches) :
    (stream b s ps).cost ≤ baseline (jobs ps.flatten) + (ps.length-1)*min b 6 := by
  induction ps generalizing s with
  | nil => simp [stream]
  | cons p ps ih =>
    let q := chooseBatch s (jobs p) b ps.isEmpty
    let t := exitState s q.marks
    have next := ih t
    have cheap := (optimalAt s (jobs p)).2 _ _ (plain s (jobs p))
    have good := validChoice s (jobs p) b ps.isEmpty
    have join : baseline (jobs (p++ps.flatten)) =
        baseline (jobs p)+baseline (jobs ps.flatten) := by
      simp only [jobs,baseline,List.map_append,List.sum_append]
    rw [stream,List.flatten_cons,join,List.length_cons,Nat.add_sub_cancel]
    change q.cost+(stream b t ps).cost ≤ _
    by_cases last : ps.isEmpty = true
    · have eq : q.cost = value s (jobs p) := (good.2.2.2.1 last).1
      have done : ps = [] := List.isEmpty_iff.mp last
      rw [eq,done]
      simpa [stream,jobs,baseline] using cheap
    · have step : q.cost ≤ value s (jobs p)+min b 6 := good.2.2.1
      have pos : 0 < ps.length :=
        List.length_pos_iff.mpr (fun e => last (List.isEmpty_iff.mpr e))
      have blocks : ps.length * min b 6 =
          (ps.length-1)*min b 6 + min b 6 := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel pos]
      omega

theorem zero (s : State) (ps : Batches) :
    (stream 0 s ps).cost ≤ baseline (jobs ps.flatten) := by
  simpa using guarded 0 s ps

theorem absolute (b : Nat) (s : State) (ps : Batches) :
    (stream b s ps).cost ≤ ps.flatten.flatten.length+3*ps.flatten.length+
      (ps.length-1)*min b 6 :=
  Nat.le_trans (guarded b s ps) (Nat.add_le_add_right (ceiling _) _)

end Robust

end RCompress.Zstd.Templates.Schedule
