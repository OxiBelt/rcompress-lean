import RCompress.Formats.Brotli.Segmentation.PrefixBudget

namespace Experiments.MDStatsStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Lane

def run : IO Unit := do
  IO.println "length,height,merges,digits,population,stages,serial"
  for n in [:257] do
    let h := height n
    let c := account h n
    let weight := ((List.range 9).filter (fun i => (n-1).testBit i)).length
    let mut w := n
    let mut joins := 0
    let mut stages := 0
    let mut digits := 0
    for _ in [:h] do
      let pairs := (List.range w).filter fun i => i%2 == 1
      let needed := pairs.filter fun i => i+1 < w
      joins := joins+needed.length
      digits := digits+pairs.length
      if !pairs.isEmpty then stages := stages+1
      if !needed.isEmpty then stages := stages+1
      w := (w+1)/2
    unless joins+weight == n-1 && c == Lane.Cost.mk joins digits stages &&
        weight == ones (n-1) && stages == 2*h-1 do throw <| IO.userError "work"
    IO.println s!"{n},{h},{joins},{digits},{weight},{stages},{n-1}"

end Experiments.MDStatsStudy
