import RCompress.Formats.Zstd.Templates.Schedule.Robust.SequentialRisk

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

theorem noJobs (s : State) : value s [] = 0 :=
  Nat.eq_zero_of_le_zero ((optimalAt s []).2 [] 0 (.nil s))

/-- The upper certificate accumulates the actual per-cut risk,
    which may be strictly smaller than the uniform worst case. -/
theorem accumulated (b : Nat) (s : State) (ps : Batches) :
    (stream b s ps).cost ≤ value s (jobs ps.flatten)+(stream b s ps).risk ∧
    (stream b s ps).risk ≤ 14*(ps.length-1) := by
  induction ps generalizing s with
  | nil => simp [stream]
  | cons p ps ih =>
    let q := chooseBatch s (jobs p) b ps.isEmpty
    let t := exitState s q.marks
    have next := ih t
    have good := validChoice s (jobs p) b ps.isEmpty
    have join : jobs (p++ps.flatten) = jobs p ++ jobs ps.flatten := List.map_append
    rw [stream,List.flatten_cons,join,List.length_cons]
    change q.cost+(stream b t ps).cost ≤ value s (jobs p++jobs ps.flatten)+
      (q.risk+(stream b t ps).risk) ∧ q.risk+(stream b t ps).risk ≤ 14*(ps.length+1-1)
    by_cases last : ps.isEmpty = true
    · have z : q.cost = value s (jobs p) ∧ q.risk = 0 := good.2.2.2.1 last
      rw [z.1,z.2]
      have empty : ps = [] := List.isEmpty_iff.mp last
      simp [empty,stream,jobs]
    · have le : q.risk ≤ 14 := good.2.1
      have active : Within s (jobs p) q.marks q.cost q.risk :=
        good.2.2.2.2 (Bool.eq_false_iff.mpr last)
      have cut := active (jobs ps.flatten)
      have pos : 0 < ps.length :=
        List.length_pos_iff.mpr (fun eq => last (List.isEmpty_iff.mpr eq))
      change q.cost+value t (jobs ps.flatten) ≤ _ at cut
      omega

theorem bound (b : Nat) (s : State) {ps : Batches} (ready : Ready ps) :
    value s (jobs ps.flatten) ≤ (stream b s ps).cost ∧
    (stream b s ps).cost ≤ value s (jobs ps.flatten)+14*(ps.length-1) := by
  obtain ⟨_,path,_⟩ := schedule b s ready
  have := accumulated b s ps
  exact ⟨(optimalAt _ _).2 _ _ path,by omega⟩

end Robust

end RCompress.Zstd.Templates.Schedule
