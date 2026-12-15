import RCompress.Formats.Gzip.ValidationMinimax

open RCompress Gzip Gzip.Subfields Gzip.Subfields.Check

namespace GMinimaxStudy

def trial (l : UInt8) : IO Unit := do
  let a := (bytes (Fan.layout l 0)).toArray
  let m := a.size
  let direct := baseline m
  let saved := Fan.reuse l
  let old := Fan.plan l
  let far := a.set! 3 255
  let oneStep := a.set! 3 1
  let fresh := a.set! 0 85
  let alternate := far.set! (m-253) 255
  let early := far.set! (4+l.toNat+1) 0
  let base := [("template",a),("first-id",fresh),("one-step",oneStep),
    ("all-payload",far),("early-difference",early),("late-difference",alternate)]
  let more := if l.toNat%32 == 0 || l.toNat == 251 then
      [("dense",(bytes (exampleOf (m/4-1) (m%4))).toArray),
       ("single",(bytes (exampleOf 0 (m-4))).toArray)]
    else []
  for (kind,data) in base++more do
    let (good,ordinary) := play data direct 0
    let (ok,improved) := play data saved 0
    let (other,original) := play data old 0
    unless data.size == m && good && ok && other && improved ≤ ordinary+765 &&
        Check.region data 0 m && ordinary == reads data 0 m do
      throw <| IO.userError "cap"
    let best := min ordinary (min improved original)
    if kind == "late-difference" then
      unless ordinary+765 == improved do throw <| IO.userError "sharp"
    if kind == "template" then
      unless improved+1 == ordinary do throw <| IO.userError "gain"
    IO.println s!"{m},{kind},{ordinary},{original},{improved},{best},{improved-ordinary}"

end GMinimaxStudy

def main : IO Unit := do
  IO.println "bytes,layout,direct,restart,reuse,best,excess"
  for i in [:252] do GMinimaxStudy.trial (UInt8.ofNat i)
