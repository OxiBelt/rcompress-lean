import RCompress.Formats.Zstd.Templates.Schedule.BudgetFrame

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Adverse

def spacer : Bytes := List.replicate 37 0 ++ [255]
def row (h : Nat) := List.replicate h spacer ++ [Tie.xs]
def batches (h k : Nat) : Batches := List.replicate k (row h)
def input (h k : Nat) := (batches h k).flatten
def unitCost (h : Nat) := h*41+41

theorem fixed : job spacer = ⟨41,27,[]⟩ := by decide +kernel

theorem rowLen (h : Nat) : (row h).length = h+1 := by simp [row]

theorem equalSizes {h : Nat} {x : Bytes} (hit : x ∈ row h) : x.length = 38 := by
  simp only [row,List.mem_append,List.mem_replicate,List.mem_singleton] at hit
  rcases hit with ⟨_,rfl⟩|rfl
  · decide
  · exact Tie.n

theorem padding (h : Nat) :
    solve (jobs (row h)) = solve [job Tie.xs] ∧
    baseline (jobs (row h)) = unitCost h := by
  induction h with
  | zero =>
    rw [show row 0 = [Tie.xs] by rfl]
    exact ⟨rfl,by simp [jobs,baseline,unitCost,jobTie]⟩
  | succ h ih =>
    have eq : jobs (row (h+1)) = job spacer :: jobs (row h) := by
      simp [jobs,row,List.replicate_succ]
    rw [eq,solve,ih.1,fixed]
    constructor
    · rfl
    · have total := ih.2
      simp only [baseline,List.map_cons,List.sum_cons,unitCost] at total ⊢
      omega

theorem undecided (h : Nat) :
    value none (jobs (row h)) = unitCost h ∧ endAt none (jobs (row h)) = none := by
  simp only [value,price,endAt,decisionAt,(correct _).2.2,(padding h).1,(padding h).2,jobTie]
  exact ⟨Nat.sub_zero _,rfl⟩

theorem misses (h k : Nat) : bill none (batches h k) = k*unitCost h := by
  induction k with
  | zero => simp [batches,bill]
  | succ n ih =>
    rw [show batches h (n+1) = row h :: batches h n from List.replicate_succ,
      bill,(undecided h).1,(undecided h).2,ih,Nat.succ_mul,Nat.add_comm]

end Adverse

end RCompress.Zstd.Templates.Schedule
