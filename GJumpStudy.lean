import RCompress.Formats.Gzip.GJumpModel

open RCompress Gzip Gzip.Subfields

namespace GJumpStudy
open Check

def first (lo : UInt8) : Array UInt8 :=
  let jump := [0,1,252,0] ++ List.replicate 252 7
  ([0,1,lo,0] ++ List.replicate lo.toNat 7 ++ (List.replicate 255 jump).flatten).toArray

def test (lo : UInt8) : IO Unit := do
  let a := first lo
  let mut checked := 0
  let mut next := 0
  let mut high := 0
  let mut least := a.size
  let mut greatest := 0
  let must := mustSee 0 lo
  unless a.size < 65536 && must.length == 509 && must.eraseDups == must do
    throw <| IO.userError "coverage"
  for k in [:256] do
    let b := a.set! 3 (UInt8.ofNat k)
    unless region b 0 b.size do throw <| IO.userError "unseen high byte"
    let cost := reads b 0 b.size
    least := min least cost
    greatest := max greatest cost
    checked := checked+1
    let pos := nextAt 0 lo k
    if k < 255 then
      unless must.contains (pos+1) && !region (b.set! (pos+1) 0) 0 b.size do
        throw <| IO.userError "second"
      next := next+1
      if k > 0 then
        unless must.contains (pos+3) && !region (b.set! (pos+3) 255) 0 b.size do
          throw <| IO.userError "high"
        high := high+1
  IO.println s!"{lo},{a.size},{checked},{next},{high},{least},{greatest}"

end GJumpStudy

def main : IO Unit := do
  IO.println "low,bytes,accepted,second_witnesses,high_witnesses,min_ordinary,max_ordinary"
  for lo in [0,1,7,33,63,127,251] do GJumpStudy.test lo
