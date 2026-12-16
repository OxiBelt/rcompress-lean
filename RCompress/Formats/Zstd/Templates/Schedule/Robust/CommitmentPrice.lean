import RCompress.Formats.Zstd.Templates.Schedule.Robust.SparseDecision

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

def estimate (l : Ledger) (js : List Job) := baseline js-l.base.saved

theorem probeBaseline (t : State) : (gate t).plain = credit t+offset t := by
  cases t with
  | none => exact emptyPrice
  | some a => rw [(fees a).1,Nat.add_comm]

theorem retained (s : State) (js : List Job) :
    value s js+(run s js).base.saved = baseline js := by
  have eq := saturated none (backward s js)
  have base : baseline (backward s js) = baseline js+(credit s+offset s) := by
    simp [backward,baseline,List.map_reverse,probeBaseline]
  rw [base,Profile.best] at eq
  change value none (js.reverse++[gate s])+(loop (backward s js)).base.saved = _ at eq
  rw [reverseBase] at eq
  rw [run_eq,forward]
  omega

theorem accurate (s : State) (js : List Job) : estimate (run s js) js = value s js := by
  rw [estimate,← retained s js,Nat.add_sub_cancel]

theorem insurance (s : State) (js : List Job) :
    extraPrice (benefit s js) ≤ 6 := by
  let t := peak (benefit s js)
  have cap : credit t ≤ 14 := by
    cases t with
    | none => decide
    | some a => exact (costBound (s := none) (a := a)).2
  unfold extraPrice protect premium
  split
  · unfold t at cap;omega
  · decide

def costly : Bytes := List.replicate 25 240 ++ [255]

theorem testCost : job costly = ⟨29,21,[240]⟩ := by decide +kernel

theorem sharpSix :
    extraPrice (benefit none [job costly]) = 6 ∧
    allowance (benefit none [job costly]) = 6 := by
  obtain ⟨_,h,k⟩ := onePass none [job costly]
  rw [← h,← k,testCost]
  decide +kernel

theorem paidBound (s : State) (js : List Job) :
    paid s js ≤ value s js+6 ∧ paid s js ≤ baseline js+6 := by
  have c := insurance s js
  have := retained s js
  rw [paid];omega

end Robust

end RCompress.Zstd.Templates.Schedule
