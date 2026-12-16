import RCompress.Formats.Zstd.Templates.Schedule.Robust.RiskOracle

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

theorem uniqueLeader {s : State} {js : List Job} {a : State}
    (only : ∀ t, t ≠ a → benefit s js t = 0) :
    allowance (benefit s js) ≤ credit a/2 := by
  by_cases isLead : peak (benefit s js) = a
  · have zero : second (benefit s js) a ≤ 0 :=
      second_iff.mpr (fun t ne => Nat.le_of_eq (only t (Ne.symm ne)))
    rw [allowance,protect,premium,isLead]
    omega
  · rw [allowance,only _ isLead,Nat.zero_min];exact Nat.zero_le _

theorem single {js : List Job} (a : Origin)
    (exclusive : ∀ j ∈ js, ∀ b ∈ active j, b = a) :
    (decideBatch none js).risk ≤ credit (some a)/2 ∧ (decideBatch none js).risk ≤ 7 := by
  have lim := uniqueLeader (s := none) (js := js) (a := some a) (by
    intro t ne
    cases t with
    | none => exact noBenefit _ _
    | some b =>
      apply zeroOutside
      intro present
      simp only [pool,List.mem_cons,Option.some_ne_none,false_or,List.mem_map,
        Option.some.injEq,exists_eq_right,List.mem_flatMap] at present
      obtain ⟨j,hit,member⟩ := present
      exact ne (congrArg some (exclusive _ hit b member)))
  have hi : credit (some a) ≤ 14 := (costBound (a := a) (s := none)).2
  rw [decision]
  dsimp only
  exact ⟨lim,by omega⟩

def midpoint : Bytes := List.replicate 23 240 ++ [255]

theorem seven : (decideBatch none [job midpoint]).risk = 7 := by
  have j : job midpoint = ⟨27,20,[240]⟩ := by decide +kernel
  rw [j]
  decide +kernel

theorem tieFree :
    let q := predict [Tie.xs]
    q.cost = 41 ∧ q.risk = 0 ∧ q.marks = [⟨0,240⟩] := by
  simp only [predict,jobs,List.map_cons,List.map_nil,jobTie]
  decide +kernel

end Robust

end RCompress.Zstd.Templates.Schedule
