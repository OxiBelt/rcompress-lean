import RCompress.Formats.Zstd.Templates.Schedule.BudgetFrame
import RCompress.Formats.Zstd.Huffman.Pairs.LaneTiming

namespace RCompress.Zstd.Templates.Schedule
open Huffman

theorem capacity {w : Nat} (k : Nat) (xs : Bytes) (le : xs.length ≤ (k+1)*w) :
    ∀ x ∈ cuts w xs k, x.length ≤ w := by
  induction k generalizing xs with
  | zero => simpa [cuts] using le
  | succ k ih =>
    rw [Nat.succ_mul] at le
    rw [cuts,List.forall_mem_cons]
    exact ⟨by rw [List.length_take];omega,ih _ (by rw [List.length_drop];omega)⟩

theorem resident {h n : Nat} {xs : Bytes} {p : List Bytes}
    (hit : p ∈ divide h (pieces n xs)) (s : State) :
    p.length ≤ max h 1 ∧ p.flatten.length ≤ max h 1 * Group.width n ∧
    touches (jobs p) ≤ max h 1 * 16 ∧
    (decisionAt s (jobs p)).length ≤ max h 1 ∧
    (loop (jobs p)).rows.size = 241 := by
  obtain ⟨eq,_,lim,_⟩ := division h (pieces n xs)
  have count := lim p hit
  have each : ∀ x ∈ p, x.length ≤ Group.width n := by
    intro x m
    have mem := List.mem_flatten.mpr ⟨p,hit,m⟩
    rw [eq] at mem
    exact capacity _ xs (Group.enough xs n) x mem
  have bytes : p.flatten.length ≤ p.length * Group.width n :=
    Pairs.capacity (bs := p.flatten) ⟨rfl,each⟩
  have marks := length (optimalAt s (jobs p)).1
  rw [jobs,List.length_map] at marks
  exact ⟨count,Nat.le_trans bytes (Nat.mul_le_mul_right _ count),
    Nat.le_trans (workload p) (Nat.mul_le_mul_right _ count),
    Nat.le_trans marks count,(correct _).1⟩

theorem edits (ps : Batches) :
    (ps.map (fun p => touches (jobs p))).sum = touches (jobs ps.flatten) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,List.sum_cons,ih,List.flatten_cons,writes,writes,writes]
    simp only [jobs,work,List.map_append,List.sum_append]

end RCompress.Zstd.Templates.Schedule
