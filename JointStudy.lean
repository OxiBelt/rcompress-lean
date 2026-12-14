import RCompress.StudyBase

open RCompress Deflate Deflate.Dynamic Deflate.Describe Deflate.Describe.Joint PrefixCode

def recordHeader (name : String) (ts : List LZ.Token) : IO Unit := do
  let b := Training.train ts
  let ws := input b
  let bs := batches ws
  let mut reachable := 0
  let mut candidates := 0
  let mut best : Option Joint.Choice := none
  for r in [:8] do
    let t := solveTable (rates bs r) symbols
    unless t.size == 129 do throw <| IO.userError "capacity table extent"
    for h in heads do
      let capacity := headBits r h
      if capacity > 128 || (cell t (128-capacity)).isNone then continue
      reachable := reachable+1
      let some x := complete bs r t h | continue
      candidates := candidates+1
      match best with
      | none => best := some x
      | some prior => if x.price < prior.price then best := some x
  let some x := best | throw <| IO.userError "no header"
  let some z := prepare .complete b x.fields | throw <| IO.userError "invalid header choice"
  let some (decoded,tail) := readHeader .complete z.bits | throw <| IO.userError "header decode"
  let original := (standard.encode b).length
  unless tail.isEmpty && decoded.literals == b.literals && decoded.distances == b.distances &&
      x.price == z.length && z.length == z.bits.length && z.length ≤ original do
    throw <| IO.userError "cost or header disagreement"
  let zeroWork := trials (group bs 0)
  let positiveWork := trials bs - zeroWork
  let requests := 64*positiveWork + reachable*zeroWork
  let fields := String.join (x.fields.map toString)
  let body := PM.pathCost (histogram b.literals.length (Training.left ts)) b.literals +
    PM.pathCost (histogram b.distances.length (Training.right ts)) b.distances + Training.extras ts
  let bytes := (x.price+body+10)/8
  IO.println s!"{name},{ws.length},{reachable},{candidates},{positiveWork},{zeroWork},{requests},{3*trials bs},{original},{z.length},{original-z.length},{x.fields.length},{fields},{bytes}"
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  IO.println "input,widths,reachable,valid,positive_trials,zero_trials,joint_trials,menu_trials,menu_bits,best_bits,saved,hclen,fields,bytes"
  if args.isEmpty then
    recordHeader "empty" []
    recordHeader "alphabet" ((List.range 256).map (LZ.Token.lit ∘ UInt8.ofNat))
  for f in args do
    let xs := (← IO.FS.readBinFile f).toList
    recordHeader ((System.FilePath.mk f).fileName.getD f) ((Training.shortest 65536 16).tokens [] xs)
