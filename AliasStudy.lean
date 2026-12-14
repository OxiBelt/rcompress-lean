import RCompress.StudyBase

open RCompress Zstd Group

def testFile (name : String) (xs : Bytes) (b : Nat) : IO Unit := do
  let src := greedy (min b 65536) 16
  let eng := routed src
  let mut left := xs
  let mut current := noTracks
  let mut total : DP.Events := {}
  let mut n := 0
  let mut bytes := plainHeader.bytes.length
  let steps := turns xs b + 1
  for i in [:steps] do
    let (part,rest) := left.splitAt b
    let qs := sequences src part
    let some (ds,_) := requests current.repeats qs | throw <| IO.userError "lost request"
    let events := DP.scan (DP.start current.repeats) {} ds
    unless events.fastBill + 4*qs.length ≤ events.base 3 &&
        events.skipped + events.routed == qs.length && events.labels*4 == checks current.repeats qs do
      throw <| IO.userError "counter disagreement"
    let flag := i+1 == steps
    let p := pick eng current part flag
    let ref := pick (engine src true) current part flag
    unless p.1 == ref.1 && p.2.repeats == ref.2.repeats do throw <| IO.userError "different block"
    total := total.plus events
    n := n + qs.length
    bytes := bytes + p.1.bytes.length
    left := rest
    current := p.2
  let t := total
  let cheap := if t.base 1 < t.fastBill then "filter" else if t.base 1 = t.fastBill then "tie" else "routed"
  let middle := if t.maskedFilter 2 < t.maskedSlots then "filter"
    else if t.maskedFilter 2 = t.maskedSlots then "tie" else "routed"
  unless t.maskedFilter 1 + n ≤ t.maskedSlots && t.maskedSlots + 4*n ≤ t.maskedFilter 3 do
    throw <| IO.userError "schedule bound"
  IO.println s!"{name},{b},{bytes},{n},{t.labels},{t.candidates},{t.guards},{t.skipped},{t.routed},{t.remaining},{t.writes},{t.base 3},{t.base 1},{t.fastBill},{cheap},{t.maskedFilter 1},{t.maskedFilter 2},{t.maskedFilter 3},{t.maskedSlots},{middle}"
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  IO.println "input,width,bytes,requests,labels,expanded,guards,skipped,routed,remaining,writes,filter3,filter1,fast,cheaper_at_1,mask1,mask2,mask3,slots,mask_cheaper_at_2"
  if args.isEmpty then
    for n in [4,17,257,4097] do
      testFile s!"period-{n}" ((List.range 65536).map fun i => UInt8.ofNat ((i%n)*37)) 8192
  for file in args do
    let xs := (← IO.FS.readBinFile file).toList
    for b in [4096,32768,131072] do
      testFile ((System.FilePath.mk file).fileName.getD file) xs b
