import RCompress.Formats.Container.ActionScan

open RCompress Wire Container Container.Stream

def check (prior : List Entry) (n : Nat) (data : Bytes) : IO (Bool × Nat × Nat) := do
  let q := Match.openDir 29 (Match.start prior)
  let f := Segment.scanner Match.stream q n
  let out := f.feed f.start data
  let ref := if data.length < n then none else
    (Match.directory (.prior prior.reverse) 29 [data.take n]).map (·,data.drop n)
  let used := f.calls f.start data
  unless used ≤ min n data.length && Scanner.finish out == ref do throw <| IO.userError "size"
  let mut pauses := 0
  for j in [:data.length+1] do
    let piece := data.take j
    let (step,left) := f.feed f.start piece
    if let .need t := step then
      unless n == j+t.more+1 && left == [] do throw <| IO.userError "pending"
      pauses := pauses+1
    unless Scanner.finish (f.feed step (left++data.drop j)) == ref do
      throw <| IO.userError "advance"
  return (ref.isSome,used,pauses)

def main : IO Unit := do
  IO.println "entries,bytes,tests,accepted,steps,pauses,cuts"
  for n in [0,1,2,4,8,16] do
    let es := (List.range n).map fun i => Entry.mk (4+128*i) [1,2,3,UInt8.ofNat i]
    let raw := (Directory.mk 127 es).put
    let sentinel : Bytes := [128,0,0,7,9]
    let data := raw++sentinel
    let mut calls := 0
    let mut total := 0
    let mut accepted := 0
    let mut pending := 0
    for seen in [[],es,es.reverse] do
      for k in List.range (data.length+2) ++ [2^63-1] do
        let (good,steps,cuts) ← check seen k data
        calls := calls+steps
        pending := pending+cuts
        total := total+1
        if good then accepted := accepted+1
    IO.println s!"{n},{raw.length},{total},{accepted},{calls},{pending},{total*(data.length+1)}"
