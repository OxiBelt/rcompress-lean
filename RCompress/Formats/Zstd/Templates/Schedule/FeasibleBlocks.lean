import RCompress.Formats.Zstd.Templates.Schedule.ActiveOrigins

namespace RCompress.Zstd.Templates.Schedule
open Huffman

def job (xs : Bytes) : Job :=
  ⟨(selectBlock false xs).bytes.length,reuseCost xs.length,origins xs⟩

def jobs (chunks : List Bytes) := chunks.map job

theorem plainCost (xs : Bytes) (last : Bool) :
    (selectBlock last xs).bytes.length = (job xs).plain := by
  change _ = (selectBlock false xs).bytes.length
  rw [Block.length,Block.length]
  unfold selectBlock
  split <;> rfl

theorem codedCost (s : State) (a : Origin) (xs : Bytes) (last : Bool) :
    ((Plan.mk a (decide (s ≠ some a))).block last xs).bytes.length =
      (job xs).reuse+charge s a := by
  have fees := blockPrices a xs last
  by_cases yes : s = some a
  · subst s
    rw [decide_eq_false (show ¬ (some a ≠ some a) by simp),charge,ite_eq_left rfl,Nat.add_zero]
    exact fees.1
  · rw [charge,ite_eq_right yes,decide_eq_true yes]
    exact fees.2

theorem live (xs : Bytes) : (active (job xs)).length ≤ 16 := by
  rw [active]
  split
  next less =>
    apply narrow
    intro e
    subst xs
    have right : (job []).plain = 3 := by
      simp [job,selectBlock,Block.length]
    have lower : 4 ≤ (job []).reuse := by
      change 4 ≤ reuseCost 0
      unfold reuseCost
      omega
    omega
  next => exact Nat.zero_le _

theorem workload (chunks : List Bytes) :
    touches (jobs chunks) ≤ chunks.length*16 := by
  rw [← show (jobs chunks).length = chunks.length by simp [jobs]]
  apply work_bound
  intro j hit
  obtain ⟨xs,_,rfl⟩ := List.mem_map.mp hit
  exact live xs

theorem ceiling (chunks : List Bytes) :
    baseline (jobs chunks) ≤ chunks.flatten.length+3*chunks.length := by
  induction chunks with
  | nil => simp [jobs,baseline]
  | cons x xs ih =>
    have bound := select_no_larger false x
    rw [plainCost] at bound
    simp only [jobs,baseline,List.map_cons,List.sum_cons,List.length_cons,List.flatten_cons,
      List.length_append] at ih ⊢
    omega

end RCompress.Zstd.Templates.Schedule
