import RCompress.Formats.Container.BacklogCredit

import RCompress.Experiments.DirectoryInputs

open RCompress RCompress.Container RCompress.Container.Stream Experiments.Box

namespace LBacklogStudy

def inputs := LayoutTests.files {} ++
  [("interrupted",keepPair Experiments.Interrupt.five 10 2 3),
   ("dictionary",rawRepeat [65,66,67,68] 1000),
   ("notes",Builder.emit {} (annotated Access.Examples.key))]

def check (p : Policy) (s : Brotli.Standard) (k : Nat) (label : String) (xs : Bytes) : IO Unit := do
  let mut failed := 0
  let mut openWord := 0
  let mut done := 0
  let mut largest := 0
  let mut peakHeld := 0
  for i in [0:xs.length+1] do
    let ys := xs.take i
    let cut := i/3
    let packets := [ys.take cut,[],ys.drop cut]
    match Extraction.suspended p s k full packets with
    | none => failed := failed+1
    | some (.header rest) =>
      unless ys++rest == Frame.signature do throw <| IO.userError "signature"
    | some (.words phase) =>
      let (pos,layout,m,j) := match phase with
        | .boundary z | .inside z _ => z
      let some file := Frame.parse (ys.take pos) | throw <| IO.userError "delivered"
      let charged := declared file.entries
      let count := Collection.mass m.collected.bank.chunks
      let some (replay,remain) := execute p s {} k file.entries | throw <| IO.userError "run"
      unless pos ≤ i && charged+j == k && count == charged && m.collected.volume+j ≤ k &&
          layout == LayoutState.result p.profile file.flags file.entries &&
          replay.exported == m.exported && remain == j do
        throw <| IO.userError "charge or prefix"
      largest := max count largest
      match phase with
      | .boundary _ =>
        unless pos == i do throw <| IO.userError "consumed"
        done := done+1
      | .inside _ state =>
        unless pos < i && retained state ≤ i-pos do throw <| IO.userError "retention"
        openWord := openWord+1
        peakHeld := max peakHeld (retained state)
  IO.println s!"{label},{k},{xs.length+1},{failed},{done},{openWord},{largest},{peakHeld}"

end LBacklogStudy

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "tables"
  IO.println "workload,credit,checks,failed,boundary,inside,max_charge,max_waiting"
  for (label,xs) in LBacklogStudy.inputs do
    for k in [0,1,5,55,56,1003,1004] do
      LBacklogStudy.check {key := some Access.Examples.key} s k label xs
