import RCompress.Formats.Gzip.ValidationLandings

open RCompress Gzip Gzip.Subfields Gzip.Subfields.Check

namespace GLandStudy

def source (low : UInt8) : Array UInt8 :=
  let block := [0,1,252,0] ++ List.replicate 252 7
  ([0,1,low,0] ++ List.replicate low.toNat 7 ++ (List.replicate 255 block).flatten).toArray

def trial (low : UInt8) : IO Unit := do
  let src := source low
  let before := nextAt 0 low 0
  let expected := (List.range 255).flatMap fun k =>
    let pos := before+256*k
    [pos+1,pos+2,pos+3]
  let actual := mustSee 0 low ++ ((before+3) :: Landing.lows 0 low)
  unless expected.length == 765 && expected == actual.mergeSort &&
      src.size == nextAt 0 low 255 do throw <| IO.userError "sites"
  let mut accepted := 0
  let mut rejected := 0
  for k in [:256] do
    let candidate := src.set! 3 (UInt8.ofNat k)
    unless Check.region candidate 0 candidate.size &&
        reads candidate 0 candidate.size == 3*(256-k) do
      throw <| IO.userError "allowed jump"
    accepted := accepted+1
    if k == 255 then continue
    let j := before+256*k
    for (place,value) in [(j+1,0),(j+2,251),(j+3,255)] do
      let bad := candidate.set! place value
      unless !Check.region bad 0 bad.size do throw <| IO.userError "essential"
      rejected := rejected+1
  IO.println s!"{low},{src.size},{accepted},{expected.length},{rejected},{actual.length+2},768,3"

end GLandStudy

def main : IO Unit := do
  IO.println "low,size,jumps,interior_sites,mutation_witnesses,certificate,near_baseline,far_baseline"
  for i in [0,1,7,13,63,127,248,249,250,251] do GLandStudy.trial i
