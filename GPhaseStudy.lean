import RCompress.Formats.Gzip.GPhaseModel

open RCompress Wire.Observation Wire.Observation.Phase Gzip Gzip.Subfields

namespace GPhaseStudy

def oracle : IO Unit := do
  let mut checks := 0
  let mut profiles := 0
  for n in [:12] do
    for mask in [:2^n] do
      let sites := (List.range n).filter mask.testBit
      for w in [1:13] do
        let mut sum := 0
        for p in [:w] do
          let distinct := (sites.map (lineAt w p)).eraseDups
          sum := sum+distinct.length
          checks := checks+1
        let bill := match sites with
          | [] => 0
          | x::xs => w+gaps w x xs
        unless sum == bill do throw <| IO.userError "profile"
        profiles := profiles+1
  IO.println s!"{profiles} demand sets with widths, {checks} phases"

end GPhaseStudy

def main (args : List String) : IO Unit := do
  if args == ["--oracle"] then return ← GPhaseStudy.oracle
  IO.println "layout,width,numerator,denominator,visits,baseline_visits"
  for (name,xs) in layouts do
    let a := (bytes xs).toArray
    for w in [1,2,3,4,7,8,12,16,24,32,48,64,128] do
      let some charge := estimate w a | throw <| IO.userError "estimate"
      unless charge == sumPrice w xs && charge ≤ 4*xs.length*w do
        throw <| IO.userError "bill"
      IO.println s!"{name},{w},{charge},{w},{xs.length},{w*xs.length}"
