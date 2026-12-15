import RCompress.Formats.Gzip.ValidationWorst

open RCompress Gzip Gzip.Subfields Gzip.Subfields.Check

namespace GWorstStudy

def orders (l : UInt8) : List (String × List Nat) :=
  let as := Fan.inner l
  let flip := as.reverse
  let zig := as.filter (fun i => i%2 == 0) ++ as.filter (fun i => i%2 != 0)
  [("direct",[1,2]++as),("reverse",flip++[2,1]),
    ("staged",1::(zig++[2])),("rotated",as.drop 511++as.take 511++[1,2])]

def run (l : UInt8) : IO Unit := do
  let original := (bytes (Fan.layout l 0)).toArray
  let reference := baseline original.size
  for (name,sites) in orders l do
    unless sites.mergeSort == Fan.sites l do throw <| IO.userError "coverage"
    let reader := guided original reference sites
    let i := (sites.filter (3 < ·)).getLast?.getD 0
    let lane := (i-(4+l.toNat))%256
    let value : UInt8 := if lane == 1 then 0 else if lane == 2 then 251 else 255
    let broken := original.set! i value
    let alt := broken.set! 3 255
    let early := play original reader 0
    let late := play alt reader 0
    let best := play alt reference 0
    unless early == (true,767) && !(play broken reader 0).1 &&
        best == (true,3) && late.1 && late.2 ≥ 768 && late.2 ≤ 770 do
      throw <| IO.userError "adversary"
    IO.println s!"{l.toNat},{name},{i},{early.2},{late.2},{best.2},{late.2-best.2}"

end GWorstStudy

def main : IO Unit := do
  IO.println "low,order,last_interior,original,modified,ordinary,loss"
  for k in [:252] do GWorstStudy.run (UInt8.ofNat k)
