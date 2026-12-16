import RCompress.Formats.Zstd.Templates.Schedule.Robust.LocalCommit

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

def stream (b : Nat) (s : State) : Batches → Packet
  | [] => ⟨[],s,0,0⟩
  | p::ps =>
    let first := send s p b ps.isEmpty
    let tail := stream b first.state ps
    ⟨first.emitted++tail.emitted,tail.state,first.cost+tail.cost,first.risk+tail.risk⟩

theorem exitBlocks (count : Nat) (s : State) (ms ns : List Mark) :
    exitState s (translate count ms ++ ns) = exitState (exitState s ms) ns := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    rw [translate,List.map_cons,List.cons_append,exitState,exitState]
    exact ih _

theorem schedule (b : Nat) (s : State) {ps : Batches} (ok : Ready ps) :
    ∃ ms, Route s (jobs ps.flatten) ms (stream b s ps).cost ∧
      (stream b s ps).emitted = render s ms ps.flatten.length ps.flatten ∧
      (stream b s ps).state = exitState s ms := by
  induction ps generalizing s with
  | nil => exact ⟨[],.nil _,rfl,rfl⟩
  | cons p ps ih =>
    have ready : Ready ps := fun x h => ok x (List.mem_cons_of_mem _ h)
    let q := chooseBatch s (jobs p) b ps.isEmpty
    let e := exitState s q.marks
    have first : Route s (jobs p) q.marks q.cost := (validChoice s (jobs p) b ps.isEmpty).1
    obtain ⟨ms,right,emit,finish⟩ := ih e ready
    have both := link first right
    have eq : jobs (p++ps.flatten) = jobs p ++ jobs ps.flatten := List.map_append
    rw [show (jobs ps.flatten).length = ps.flatten.length from List.length_map _,← eq] at both
    rw [List.flatten_cons,stream]
    refine ⟨_,both,?_,?_⟩
    · rw [stitch first right,lastFlag ready]
      exact congrArg (fun tail => segment ps.isEmpty s q.marks p.length p ++ tail) emit
    · rw [exitBlocks]
      exact finish

theorem amount (b : Nat) (s : State) (ps : Batches) :
    (Group.body (stream b s ps).emitted).length = (stream b s ps).cost := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    let x := send s p b ps.isEmpty
    have first := (transfer s p b ps.isEmpty).2
    have tail := ih x.state
    simp only [stream,Group.body,List.flatMap_append,List.length_append]
    exact congr (congrArg Nat.add first) tail

end Robust

end RCompress.Zstd.Templates.Schedule
