import RCompress.Formats.Brotli.Segmentation.BoundaryWitness

namespace Experiments.MBWitnessStudy

open RCompress Brotli Brotli.Segment

def run : IO Unit := do
  IO.println "states,length,admitted,sufficientBits,minimumBits,truncatedPairs,distinguished"
  for op in [Rewrite.ferment,.shift 7] do
    let d := Segment.width op
    let w := Segment.bits op
    let cap := 2^(w-1)
    for n in [:32] do
      let codes := states d n
      let k := ((List.range 9).find? fun cost => codes.length ≤ 2^cost).getD 9
      let mut joins := 0
      let mut found := 0
      for a in codes do
        for b in codes do
          if b < a && a%cap == b%cap then
            joins := joins+1
            let some q := (List.range d).find? (fun q => digit d a q != digit d b q)
              | throw <| IO.userError "different"
            let r := ending op 0 [leader q]
            if digit d a r != digit d b r then found := found+1
      unless joins == found && (n < limitAt op || k == w) do throw <| IO.userError "extent"
      IO.println s!"{d},{n},{codes.length},{w},{k},{joins},{found}"

end Experiments.MBWitnessStudy
