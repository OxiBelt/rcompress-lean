import RCompress.Formats.Zstd.Templates.Schedule.Robust.TwoStepPotential

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

def expansion (cuts : Nat) := if cuts = 0 then 0 else 6+3*((cuts-1)/2)

theorem amortized (b : Nat) (s : State) (ps : Batches) (i : Nat) (start : i = 0 → s = none) :
    reserve i (credit s) + (stream b s ps).cost ≤
      baseline (jobs ps.flatten)+ (6+3*((i+(ps.length-1)-1)/2)) := by
  induction ps generalizing s i with
  | nil =>
    have h := reserveLimit i s
    simpa [stream,baseline,jobs] using h
  | cons p ps ih =>
    have sep : baseline (jobs (p++ps.flatten)) =
        baseline (jobs p)+baseline (jobs ps.flatten) := by
      simp only [jobs,baseline,List.map_append,List.sum_append]
    rw [List.flatten_cons,sep,List.length_cons,Nat.add_sub_cancel]
    cases ps with
    | nil =>
      have low := (optimalAt s (jobs p)).2 _ _ (plain s (jobs p))
      have h := reserveLimit i s
      change reserve i (credit s)+(value s (jobs p)+0) ≤
        baseline (jobs p)+0 + (6+3*((i+0-1)/2))
      omega
    | cons q qs =>
      let head := withLimit s (jobs p) b
      let t := exitState s head.marks
      have step : reserve i (credit s)+head.cost ≤ baseline (jobs p)+reserve (i+1) (credit t) :=
        reserved s (jobs p) b i start
      have tail := ih t (i+1) (by simp)
      rw [List.length_cons,Nat.add_sub_cancel] at tail
      rw [List.length_cons,show i+(qs.length+1) = i+1+qs.length by omega]
      change reserve i (credit s)+(head.cost+(stream b t (q::qs)).cost) ≤ _
      omega

theorem sharpUpper (b : Nat) (ps : Batches) :
    (stream b none ps).cost ≤ baseline (jobs ps.flatten)+expansion (ps.length-1) := by
  rw [expansion]
  split
  next zero =>
    have h := guarded b none ps
    rw [zero,Nat.zero_mul] at h
    exact h
  next =>
    have h := amortized b none ps 0 (fun _ => rfl)
    rw [show reserve 0 (credit none) = 0 by rfl,Nat.zero_add,Nat.zero_add] at h
    exact h

end Robust

end RCompress.Zstd.Templates.Schedule
