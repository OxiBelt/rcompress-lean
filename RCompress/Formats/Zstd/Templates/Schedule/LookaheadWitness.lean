import RCompress.Formats.Zstd.Templates.Schedule.FrameCost
import RCompress.Formats.Zstd.Templates.Schedule.ScheduleOracle
import RCompress.Formats.Zstd.Templates.PriceTies

namespace RCompress.Zstd.Templates.Schedule
open Huffman

open Tie

theorem jobTie : job xs = ⟨41,27,[240]⟩ := by decide +kernel

theorem decision : log [xs,xs] = [⟨1,240⟩,⟨0,240⟩] := by
  rw [log,(correct _).2.2]
  simp only [jobs,List.map_cons,List.map_nil,jobTie]
  decide +kernel

theorem lookahead : frame [xs,xs] = globalFrame := by
  rw [frame,decision]
  rfl

theorem loss : (frame [xs,xs]).length+14 = localFrame.length := by
  rw [lookahead,sizes.2,sizes.1]

theorem forced : costs none (jobs [xs,xs]) = [82,82,82,68] := by
  simp only [jobs,List.map_cons,List.map_nil,jobTie]
  decide +kernel

theorem pairLoss {x y : Bytes} {a : Origin}
    (first : (job x).plain ≤ (job x).reuse+charge none a)
    (second : (job y).plain ≤ (job y).reuse+charge none a) :
    (wrap [selectBlock false x,selectBlock true y]).length ≤ (install a x y).length+14 := by
  have le : charge none a ≤ 14 := Nat.le_trans costBound.1 (costBound (s := none)).2
  have f := codedCost none a x false
  have g := codedCost (some a) a y true
  rw [decide_eq_true (by simp)] at f
  rw [decide_eq_false (by simp),charge,ite_eq_left rfl] at g
  simp only [wrap,install,Group.body,List.flatMap_cons,List.flatMap_nil,
    List.length_append,List.length_nil,f,g,plainCost]
  omega

end RCompress.Zstd.Templates.Schedule
