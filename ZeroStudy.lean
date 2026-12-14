import RCompress.StudyBase

open RCompress Deflate Deflate.Dynamic Deflate.Describe Deflate.Describe.Joint

def experiment (name : String) (ts : List LZ.Token) : IO Unit := do
  let b := Training.train ts
  let bs := batches (input b)
  let ms := group bs 0
  let mut terms := 0
  let mut reachable := 0
  let mut peak := 0
  let mut all := []
  for r in [:8] do
    let grid := Zeros.prepare bs r
    let cap := solveTable (rates bs r) symbols
    let mut live := 0
    for row in grid do
      for us in row do
        live := live + Zeros.terms us
        unless us.all (fun u => u.length ≤ 4) do throw <| IO.userError "too many terms"
    peak := max peak live
    for h in heads do
      let n := headBits r h
      if n > 128 || (cell cap (128-n)).isNone then continue
      reachable := reachable+1
      let rows := ((grid[h.1]?).getD #[])[h.2.2]?.getD []
      terms := terms + Zeros.terms rows
    let chosen := heads.filterMap (Zeros.attachFirst r cap (.shared grid))
    all := all ++ chosen
  let some best := all.minOn? Joint.Choice.price | throw <| IO.userError "missing solver output"
  let old := reachable*trials ms
  let small := 512*Zeros.setup ms
  let ranges := 512*Zeros.residualReads ms
  let new := small+ranges+terms
  unless terms ≤ reachable*4*ms.length && peak ≤ 64*4*ms.length &&
      new ≤ 9117696 do throw <| IO.userError "zero curve accounting"
  let shortcut := decide (Zeros.longest ms ≤ 2)
  let front := if old ≤ new then "direct" else "direct+cached"
  IO.println s!"{name},{ms.length},{Zeros.longest ms},{reachable},{old},{small},{ranges},{terms},{new},{peak},{best.price},{front},{shortcut},{if shortcut then reachable else 0}"
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  IO.println "input,zero_runs,longest,feasible_capacity,direct_choices,setup_choices,interval_reads,evaluated_terms,cached_sum,peak_terms,bits,frontier,isolated,closed_form_queries"
  if args.isEmpty then
    experiment "empty" []
    experiment "one" [.lit 65]
    experiment "alphabet" ((List.range 256).map fun i => LZ.Token.lit (UInt8.ofNat i))
  for f in args do
    let xs := (← IO.FS.readBinFile f).toList
    experiment ((System.FilePath.mk f).fileName.getD f) ((Training.shortest 65536 16).tokens [] xs)
