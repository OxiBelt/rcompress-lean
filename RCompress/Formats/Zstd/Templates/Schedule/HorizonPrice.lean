import RCompress.Formats.Zstd.Templates.Schedule.PacketPlans
import RCompress.Formats.Zstd.Templates.Schedule.LookaheadWitness

namespace RCompress.Zstd.Templates.Schedule
open Huffman

theorem budget (s : State) (bs : Batches) :
    value s (jobs bs.flatten) ≤ bill s bs ∧
    bill s bs ≤ value s (jobs bs.flatten)+14*(bs.length-1) ∧
    bill s bs ≤ baseline (jobs bs.flatten) := by
  induction bs generalizing s with
  | nil =>
    have opt : value s [] = 0 :=
      Nat.eq_zero_of_le_zero ((optimalAt s []).2 [] 0 (.nil s))
    simp [bill,show jobs [] = [] by rfl,opt,baseline]
  | cons x xs ih =>
    have tail := ih (endAt s (jobs x))
    have lim := boundary s (jobs x) (jobs xs.flatten)
    have cheap := (optimalAt s (jobs x)).2 _ _ (plain s (jobs x))
    have cat : jobs (x++xs.flatten) = jobs x ++ jobs xs.flatten := List.map_append
    have prices : baseline (jobs x ++ jobs xs.flatten) =
        baseline (jobs x)+baseline (jobs xs.flatten) := by
      rw [baseline,List.map_append,List.sum_append];rfl
    rw [List.flatten_cons,cat,prices,bill,List.length_cons]
    refine ⟨by omega,?_,by omega⟩
    cases xs with
    | nil => simp [bill,show jobs [] = [] by rfl]
    | cons y ys => rw [List.length_cons] at tail ⊢;omega

theorem sharpPair : bill none [[Tie.xs],[Tie.xs]] =
    value none (jobs [Tie.xs,Tie.xs])+14 := by
  simp only [bill, jobs,List.map_cons,List.map_nil,jobTie,endAt,decisionAt,value,
    (correct _).2.2]
  decide +kernel

end RCompress.Zstd.Templates.Schedule
