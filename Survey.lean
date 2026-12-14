import RCompress.StudyBase

open RCompress LZ Experiments

def survey : IO Unit := do
  IO.println "length,words,parses,greedy_losses,max_bit_gap"
  let mut first : Option Bytes := none
  let mut worst : Bytes := []
  let mut maxGap := 0
  for n in [:11] do
    let cases := words n
    let mut losses := 0
    let mut paths := 0
    let mut largest := 0
    for s in cases do
      let all := enumerate small [] s
      paths := paths + all.length
      unless all.all (fun ts => decode small [] ts == some s) do
        throw <| IO.userError s!"oracle emitted invalid path on {s}"
      let delta := gap s
      if delta > 0 then
        losses := losses + 1
        if first.isNone then first := some s
        largest := max largest delta
        if maxGap < delta then
          worst := s
          maxGap := delta
    IO.println s!"{n},{cases.length},{paths},{losses},{largest}"
  for s in (first.toList ++ [worst]).eraseDups do
    let g := greedy small [] s
    let b := best small [] s simpleBits
    IO.println s!"input={s} greedy={simpleBits g} optimum={simpleBits b}"
    IO.println s!"greedy {repr g}"
    IO.println s!"oracle {repr b}"

def main : IO Unit := survey
