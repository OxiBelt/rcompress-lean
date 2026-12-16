import RCompress.Formats.Zstd.Templates.Schedule.Robust.PolicyFrame

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

structure Work where
  seeds : Nat
  checked : Nat
  deriving Repr, BEq, DecidableEq

/-- The final batch uses the original optimizer and has no terminal
    scan. Entries count visits rather than distinct states. -/
def extraWork (b : Nat) (s : State) : Batches → Work
  | [] => ⟨0,0⟩
  | p::ps =>
    if ps.isEmpty then ⟨0,0⟩ else
      let q := withLimit s (jobs p) b
      let tail := extraWork b (exitState s q.marks) ps
      ⟨(active (seed s)).length+tail.seeds,(candidates s (jobs p)).length+tail.checked⟩

theorem visits (b : Nat) (s : State) (ps : Batches) :
    let w := extraWork b s ps
    w.seeds ≤ ps.length-1 ∧
    w.checked ≤ min (242*(ps.length-1)) (ps.length-1+work (jobs ps.flatten)) := by
  induction ps generalizing s with
  | nil => simp [extraWork]
  | cons p ps ih =>
    rw [extraWork,List.length_cons,Nat.add_sub_cancel]
    split
    · simp
    next more =>
      have pos : 0 < ps.length :=
        List.length_pos_iff.mpr (fun e => more (List.isEmpty_iff.mpr e))
      have sep : work (jobs (p::ps).flatten) = work (jobs p)+work (jobs ps.flatten) := by
        simp only [jobs,work,List.flatten_cons,List.map_append,List.sum_append]
      have cap : (active (seed s)).length ≤ 1 := by
        rw [(seedEffect s).1];cases s <;> simp
      have tail := ih (exitState s (withLimit s (jobs p) b).marks)
      dsimp only at tail ⊢
      rw [size,sep]
      omega

theorem editBill (b : Nat) (s : State) (ps : Batches) :
    let w := extraWork b s ps
    work (jobs ps.flatten)+w.seeds+w.checked ≤ 32*ps.flatten.length+2*(ps.length-1) := by
  have lim := visits b s ps
  have edits := workload ps.flatten
  rw [writes] at edits
  dsimp only at lim ⊢
  omega

end Robust

end RCompress.Zstd.Templates.Schedule
