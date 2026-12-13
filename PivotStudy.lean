import RCompress.Algorithms.PivotBisect
open RCompress CRC CRC.Pivot

namespace PivotStudy

/-- Cover the first unserved point by trying every possible location.
    The suffix beyond that interval is a strictly smaller problem. -/
def oracle (lo stop b f : Nat) : Nat := Id.run do
  if stop ≤ lo then return 0
  let mut next := Array.replicate (stop+1) 0
  for i in [:stop-lo] do
    let q := stop-1-i
    let mut best := stop+1
    for a in [:stop] do
      if a ≤ q+b && q ≤ a+f then
        let fee := if a == 0 then 0 else 1
        best := min best (fee+next[min stop (a+f+1)]!)
    next := next.set! q best
  return next[lo]!

def allSets (lo stop b f : Nat) : Nat := Id.run do
  let points := List.range stop
  let mut best := stop
  for m in [:2^(stop-1)] do
    let paid := (List.range (stop-1)).filter m.testBit |>.map (·+1)
    if paid.length < best && points.all (fun q => q < lo ||
        (0::paid).any (fun a => a ≤ q+b && q ≤ a+f)) then
      best := paid.length
  return best

def tests : IO Unit := do
  let mut count := 0
  let mut masks := 0
  for t in [:32] do
    for l in [:t+3] do
      for b in [:9] do
        for f in [:9] do
          let g := RCompress.Pivot.Grid.mk l t b f
          let expected := oracle l t b f
          unless expected == g.count do throw <| IO.userError s!"grid {repr g}"
          count := count+1
          if t ≤ 8 then
            unless allSets l t b f == expected do throw <| IO.userError "enumeration"
            masks := masks+1
          for q in [l:t] do
            let a := g.pivot q
            unless a ≤ q+b && q ≤ a+f && (0::g.anchors).contains a do
              throw <| IO.userError "bad placement"
  IO.println s!"{count} interval problems, {masks} subset comparisons"

def sweep (first h : Nat) (both : Bool) : IO Nat := do
  let p := reach first 258 both h
  let c := prepare p
  unless quote p == paidWords c do throw <| IO.userError "word count"
  let mut tests := 0
  for d in [1:259] do
    for r in [:d] do
      let mut value := 0#32
      for j in [:(258-r)/d+1] do
        let n := r+j*d
        value := value ^^^ get c.shared n
        if n ≥ first then
          let out := c.query p d n
          let a := (p.row d r).pivot j
          unless out == value && gap a j ≤ h && (both || a ≤ j) do
            throw <| IO.userError s!"query {first} {h} {both} {d} {r} {n}"
          tests := tests+1
  for n in [0,1,258,259,1024,70000] do
    unless c.hybrid p 32768 n == factor 32768 n do throw <| IO.userError "fallback"
  return tests

def verify : IO Unit := do
  let mut n := 0
  for first in [0,3] do
    for h in [0,1,2,3,4,7,8,16,31,128,258] do
      for both in [false,true] do
        n := n+(← sweep first h both)
  IO.println s!"{n} matrix queries, 44 profiles"

def frontier : IO Unit := do
  IO.println "first,bidirectional,extra_xors,extra_words,base_words,total_data_bytes,distance_rows,residue_rows,search_tests"
  for first in [0,3] do
    for both in [false,true] do
      let mut prev := 2^32
      for h in [:259] do
        let p := reach first 258 both h
        let words := quote p
        if words < prev then
          let (x,w) := pick first 258 both words
          unless x == h && w ≤ 9 do throw <| IO.userError "selection"
          let d := extent p
          IO.println s!"{first},{both},{h},{words},259,{4*(259+words)},{d},{d*(d+1)/2},{w}"
        else if words > prev then throw <| IO.userError "monotonicity"
        prev := words

end PivotStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => PivotStudy.tests
  | ["--check"] => PivotStudy.verify
  | ["--frontier"] => PivotStudy.frontier
  | _ => throw <| IO.userError "PivotStudy --oracle | --check | --frontier"
