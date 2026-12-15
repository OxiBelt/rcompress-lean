import RCompress.Formats.Gzip.ValidationSwitch

open RCompress Gzip Gzip.Subfields Gzip.Subfields.Check

namespace GSwitchStudy

def sideRecords (n : Nat) : List Subfield :=
  (List.range n).map fun i => ⟨UInt8.ofNat (i+17),19,List.replicate (i%3) 9⟩

def trial (m n : Nat) : IO Unit := do
  let pre := sideRecords m
  let tail := sideRecords n
  let start := (bytes pre).length
  let left := (bytes tail).length
  if start+left > 251 then return
  let l := UInt8.ofNat (251-start-left)
  let near := bytes (pre++Fan.layout l 0++tail)
  let d := amount l 255
  let endAt := start+4+d
  let probes := List.range start ++ (Fan.sites l).map (start+·) ++ List.range' endAt left
  let p := guided near.toArray (baseline near.length) probes
  let bad := near.set (endAt-253) 255
  let far := bad.set (start+3) 255
  let (yes,paid) := p.run near
  let (after,trace) := p.run far
  let some records := parse far | throw <| IO.userError "far"
  unless near.length == 65535 && yes && after && !accept bad && (p.run bad).1 == false &&
      records.length == m+n+1 && far.drop endAt == bytes tail &&
      General.charge start d paid == 765 && General.charge start d trace ≥ 765 &&
      (trace.contains (start+3)) && !paid.contains (start+3) &&
      paid.take (start+2+765) == trace.take (start+2+765) do
    throw <| IO.userError "switch"
  IO.println s!"{m},{n},{start},{left},{l.toNat},{paid.length},{trace.length},{General.charge start d trace},{3*records.length}"

end GSwitchStudy

def main : IO Unit := do
  IO.println "prior_records,later_records,first_byte,tail_size,low,template_cost,changed_cost,interior,changed_baseline"
  for m in [0,1,2,3,7,12,21,33,49,50] do
    for n in [0,1,3,8,19,25,33,50] do GSwitchStudy.trial m n
