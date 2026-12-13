import RCompress.Formats.Deflate.JointHeader
import RCompress.Cost.HeaderRuns
import RCompress.Oracle.Optimal

namespace RCompress.Deflate.Describe.Joint
open RCompress.Deflate.Dynamic LZ

/-- Upper envelope for a single execution of all the prices for this
    run type. Column-generation costs are tracked separately. -/
def trials (bs : List Batch) := (bs.map Batch.work).sum

theorem total_limit {bs : List Batch} :
    trials bs ≤ 141*(bs.map Batch.size).sum := by
  induction bs with
  | nil => simp [trials]
  | cons b bs ih =>
    have lim := b.limit
    have le : b.work ≤ 141*b.size := Nat.le_trans lim (Nat.mul_le_mul_right _ (by split <;> omega))
    simp only [trials,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
    omega

theorem batch_size (xs : List Nat) : ((batches xs).map Batch.size).sum = xs.length := by
  have expanded (bs : List Batch) :
      (bs.map Batch.size).sum = (bs.flatMap Batch.expand).length := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      rw [List.map_cons,List.sum_cons,ih,List.flatMap_cons,List.length_append]
      simp [Batch.expand]
  rw [expanded,decode_batches]

def positiveBranches := 8*symbols.length*129*8
def headBranches := 8*heads.length

theorem choices : positiveBranches = 123840 ∧ headBranches = 4096 := by
  rw [headBranches,head_count]
  decide +kernel

theorem count_options (bs : List Batch) : (options bs).length ≤ 4096 := by
  have cap (r) (_ : r ∈ List.range 8) : (fixed bs r).length ≤ 512 :=
    Nat.le_trans (List.length_filterMap_le ..) (Nat.le_of_eq head_count)
  simpa [options] using flatMap_bound _ _ _ cap

theorem total_widths {b : Books} (ok : CountsOK b) : (input b).length ≤ 318 := by
  rw [input,List.length_append]
  unfold CountsOK at ok;omega

theorem zero_bound {b : Books} (ok : CountsOK b) :
    4096*trials (group (batches (input b)) 0) ≤ 183656448 := by
  have sub : trials (group (batches (input b)) 0) ≤ trials (batches (input b)) := by
    generalize batches (input b) = bs
    induction bs with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      simp only [group,trials,List.filter_cons,List.map_cons,List.sum_cons] at ih ⊢
      split
      · rw [List.map_cons,List.sum_cons];omega
      · omega
  have step := total_limit (bs := batches (input b))
  rw [batch_size] at step
  have := total_widths ok
  omega

end RCompress.Deflate.Describe.Joint
