import RCompress.Formats.Gzip.SubfieldIntervals

open RCompress Wire.Observation Gzip Gzip.Subfields

namespace GLineStudy

def oracle : IO Unit := do
  let mut checks := 0
  let mut options := 0
  for n in [:9] do
    for w in [1:9] do
      for phase in [:w] do
        let line := lineAt w phase
        let groups := ((List.range n).map line).eraseDups
        let candidates := (List.range (2^groups.length)).map fun mask =>
          let loads := groups.filter mask.testBit
          (resident line n loads, loads.length)
        for mask in [:2^n] do
          let needed := (List.range n).filter mask.testBit
          let got := misses line needed
          let mut best := n+1
          for (covered,count) in candidates do
            if needed.all covered.contains then best := min best count
            options := options+1
          unless best == got.length && got == (needed.map line).eraseDups do
            throw <| IO.userError "cache"
          checks := checks+1
  IO.println s!"{checks} minima, {options} set pairs"

def report (name : String) (xs : List Subfield) : IO Unit := do
  let a := (bytes xs).toArray
  let mut rows := #[]
  for w in [1,2,3,4,7,8,12,16,24,32,48,64,128] do
    let some free := Meter.price w a | throw <| IO.userError "free"
    let mut low := 65536
    let mut high := 0
    let mut best := 0
    let mut worst := 0
    let mut sum := 0
    for phase in [:w] do
      let some k := Meter.lines (lineAt w phase) a | throw <| IO.userError "aligned"
      unless free ≤ k && k ≤ 4*xs.length do throw <| IO.userError "comparison"
      if k < low then
        low := k
        best := phase
      if k > high then
        high := k
        worst := phase
      sum := sum+k
    rows := rows.push (w,free,low,high,best,worst,sum)
  for (w,free,low,high,best,worst,sum) in rows do
    let top := !rows.any fun (v,_,l,_,_,_,_) =>
      l ≤ low && v*l ≤ w*low && (l,v*l) != (low,w*low)
    let robust := !rows.any fun (v,_,_,h,_,_,_) =>
      h ≤ high && v*h ≤ w*high && (h,v*h) != (high,w*high)
    IO.println s!"{name},{xs.length},{a.size},{w},{free},{low},{best},{high},{worst},{sum},{top},{robust}"

end GLineStudy

def main (args : List String) : IO Unit := do
  if args == ["--oracle"] then return ← GLineStudy.oracle
  IO.println "layout,items,bytes,width,free,low,best_phase,high,worst_phase,sum,best_frontier,worst_frontier"
  for (key,xs) in layouts do GLineStudy.report key xs
