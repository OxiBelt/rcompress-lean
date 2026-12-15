import RCompress.Formats.Gzip.GTurnModel

open RCompress Wire.Observation Wire.Observation.Phase Gzip Gzip.Subfields

namespace GTurnStudy

def oracle : IO Unit := do
  let mut checked := 0
  let mut terms := 0
  for n in [:12] do
    for mask in [:2^n] do
      let sites := (List.range n).filter mask.testBit
      for w in [1:13] do
        let costs := Steps.prices (build w sites)
        let wanted := (List.range w).map fun p => Int.ofNat ((sites.map (lineAt w p)).eraseDups).length
        unless costs == wanted do throw <| IO.userError "phase profile"
        checked := checked+1
        terms := terms+costs.length
  IO.println s!"{checked} vectors, {terms} prices"

def experiment (name : String) (xs : List Subfield) (full : Bool) : IO Unit := do
  let a := (bytes xs).toArray
  for w in [1,2,3,4,7,8,12,16,24,32,48,64,128] do
    let some (groups,values) := Sweep.run w a | throw <| IO.userError "directory"
    let count := (if xs.isEmpty then 0 else 1)+
      (xs.dropLast.filter (fun x => w ≤ x.data.length)).length
    unless count == groups && values.length == w &&
        4*xs.length+w*(groups-1) ≤ a.size && values.sum == sumPrice w xs do
      throw <| IO.userError "bill"
    if full then
      for p in [:w], v in values do
        unless Meter.lines (lineAt w p) a == some v.toNat && v ≥ 0 do
          throw <| IO.userError "alignment"
    let low := values.min?.getD 0
    let high := values.max?.getD 0
    IO.println s!"{name},{xs.length},{a.size},{w},{groups},{3*groups},{low},{high},{values.sum}"

end GTurnStudy

def main (args : List String) : IO Unit := do
  if args == ["--oracle"] then return ← GTurnStudy.oracle
  IO.println "layout,items,bytes,width,groups,updates,low,high,sum"
  for (key,xs) in layouts do GTurnStudy.experiment key xs (args == ["--compare"])
