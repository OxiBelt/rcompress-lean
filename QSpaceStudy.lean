import RCompress.Formats.Container.FusedRetention

open RCompress RCompress.Container RCompress.Container.Stream Match.Residency

namespace QSpaceStudy

def measure (prior : List Entry) (data : Bytes) : IO (Nat × Nat × Bool) := do
  let mut q := Match.openDir 71 (Match.start prior)
  let mut peak := (held q).total
  let mut visits := 0
  for b in data do
    let some t := Match.stream.step q b | return (peak,visits,false)
    visits := visits+1
    let a := held q
    let z := held t
    unless z.past ≤ a.past && a.future ≤ z.future && z.future ≤ a.future+1 &&
        (z.past == 0 || z.future == 0) && z.total ≤ max (Debt.bytes prior) visits do
      throw <| IO.userError "growth"
    peak := max peak z.total
    q := t
  if let some final := Match.stream.close q then
    unless peak == max (Debt.bytes prior) final.volume do throw <| IO.userError "tight"
    return (peak,visits,true)
  return (peak,visits,false)

def trial (n k mode : Nat) : IO Unit := do
  let data := (List.range n).map fun i =>
    let len := if mode == 0 then 4 else if mode == 1 then (i*137+9)%37 else 0
    Entry.mk (5+127*i) (List.replicate len (UInt8.ofNat i))
  let prior := data.take k
  let after := data.drop k
  let bytes := (Directory.mk 0 data).put
  let (peak,calls,valid) ← measure prior bytes
  let mut extra := 0
  let mut early := 0
  for change in [bytes.dropLast,bytes.modify 1 (· ^^^ 1),bytes.modify (bytes.length/2) (· ^^^ 1),
      bytes++[128],List.replicate 9 128] do
    let (_,steps,_) ← measure prior change
    extra := extra+steps
    if steps < change.length then early := early+1
  unless valid && peak == max (Debt.bytes prior) (Debt.bytes after) do
    throw <| IO.userError "matched"
  IO.println s!"{n},{k},{mode},{Debt.bytes prior},{Debt.bytes after},{bytes.length},{peak},{Debt.bytes prior+bytes.length},{calls},{extra},{early}"

end QSpaceStudy

def main : IO Unit := do
  IO.println "rows,prior,mode,past_headers,future_headers,body_without_tag,stream_header_peak,prior_plus_partial_body,cuts,altered_steps,early"
  for n in [0,1,4,16,64,127,256,1024] do
    for k in [0,1,n/4,n/2,n-1,n].eraseDups do
      if k > n then continue
      for mode in [:3] do QSpaceStudy.trial n k mode
