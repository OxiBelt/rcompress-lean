import RCompress.Formats.Zstd.Joint.PendingPrices

open RCompress LZ Zstd Zstd.Joined

namespace ZPricesStudy

def test (ts : List (List Token)) (id limit : Nat) : IO Unit := do
  let entries := ts.map fun path =>
    let z := Joined.machine.record path
    let probes := (List.range (limit+1)).map (fun p => BitPath.key p path)
    (z,probes)
  let mut total := 0
  let mut simple := 0
  let mut all := 0
  let mut flips := 0
  let mut danger := 0
  for (x,a) in entries do
    for (y,b) in entries do
      let tests := a.zip b
      let safe := Pending.test limit x y
      let paired := x.state.done == y.state.done
      unless safe == (paired && tests.all (fun t => decide (t.1.le t.2))) do
        throw <| IO.userError "comparison"
      if safe then all := all+1
      if x.state == y.state && x.bits ≤ y.bits then
        unless safe do throw <| IO.userError "refinement"
        simple := simple+1
      let l := (Pending.eval x 0).bits
      let r := (Pending.eval y 0).bits
      if paired && l ≤ r && tests.any (fun t => t.1.bits > t.2.bits) then
        danger := danger+1
        if l < r then flips := flips+1
      total := total+1
  IO.println s!"{id},{limit},{entries.length},{total},{simple},{all},{danger},{flips}"

end ZPricesStudy

def main : IO Unit := do
  IO.println "case,pending_limit,parses,pairs,same_key,uniform,immediate_unsafe,strict_reversals"
  let data : List Bytes := [List.replicate 7 1,List.replicate 8 0,
    (List.range 11).map (fun i => UInt8.ofNat (i%3)),[1,0,1,0,0,1,0,1,0,0,1]]
  for (v,id) in data.zipIdx do
    let ts := LZ.enumerate Group.limits [] v
    for p in [0,2,7,16,32] do ZPricesStudy.test ts id p
