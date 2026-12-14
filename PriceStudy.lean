import RCompress.StudyBase

open RCompress LZ Zstd Zstd.Group Zstd.Estimate

def solveWords (n : Nat) : IO Unit := do
  let inputs := Experiments.words n
  let full := Estimate.source 131072 31 131071
  let mut parses := 0
  let mut equal := 0
  let mut missed := 0
  let mut worst := 0
  let mut certified := 0
  let mut example1 := ""
  let mut example2 := ""
  for xs in inputs do
    let paths := enumerate Group.limits [] xs
    let num := score full xs
    let picked := serialized (full.tokens xs)
    let best := trial Estimate.oracle xs
    let base := (selectBlock true xs).payload.length
    let actual := 3 + min picked base
    let opt := 3 + min best base
    let low := Estimate.lower xs true num
    parses := parses + paths.length
    unless (paths.all fun ts => num ≤ Bellman.sum price ts) &&
        low ≤ opt && opt ≤ actual && 23*actual ≤ 25*opt+113 do
      throw <| IO.userError s!"inconsistent wire estimate: {repr xs}"
    if picked == best then equal := equal+1
    else if example1.isEmpty then example1 := String.join (xs.map toString)
    if actual > opt then
      missed := missed + 1
      if example2.isEmpty then example2 := String.join (xs.map toString)
    if low == actual then certified := certified + 1
    worst := max worst (actual-opt)
  IO.println s!"{n},{inputs.length},{parses},{equal},{missed},{worst},{certified},{example1},{example2}"
  (← IO.getStdout).flush

def search : IO Unit := do
  let full := Estimate.source 131072 31 131071
  let other := Group.greedy 31 131071
  for n in [15:97] do
    for k in [2:14] do
      for span in [1:13] do
        for cut in [0:13] do
          let xs := (List.range n).map (fun i => UInt8.ofNat ((i/span + i/(cut+3)) % k))
          let first := full.tokens xs
          let second := other.tokens xs
          if first == second then continue
          let base := (selectBlock true xs).payload.length
          let a := min base (serialized first)
          let b := min base (serialized second)
          if b < a then
            IO.println s!"witness n={n}, k={k}, span={span}, cut={cut}, DP={a}, greedy={b}"
            IO.println s!"source {repr xs}"
            IO.println s!"DP {Bellman.sum price first} {repr first}"
            IO.println s!"greedy {Bellman.sum price second} {repr second}"
            return
  throw <| IO.userError "no witness"

def main (args : List String) : IO Unit := do
  if args == ["--search"] then return ← search
  if let ["--inspect",word] := args then
    let xs := word.toList.map (fun c => UInt8.ofNat (c.toNat-48))
    let paths := enumerate Group.limits [] xs
    IO.println s!"paths {paths.length}"
    for encoder in [Estimate.source 131072 31 131071,Group.greedy 31 131071,Estimate.oracle] do
      let ts := encoder.tokens xs
      IO.println s!"{Bellman.sum price ts} {serialized ts} chosen {(pick (engine encoder false) noTracks xs true).1.bytes.length}: {repr ts}"
    return
  let limit := (args.head?.bind String.toNat?).getD 9
  IO.println "n,words,parses,optimal_trials,block_misses,max_loss,certified,trial_example,block_example"
  for n in [:limit+1] do solveWords n
