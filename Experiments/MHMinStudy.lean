import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Shared.Masks.CoverLowerBound

namespace Experiments.MHMinStudy

open RCompress RCompress.Shared RCompress.Shared.Masks
open RCompress.Brotli Brotli.Segment Brotli.Segment.Tile

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let a : WordList := ⟨[0,0,0,0,1,2],Array.replicate 28 65⟩
  let b : WordList := ⟨[0,0,0,0,2,1],Array.replicate 26 70⟩
  let l : Masks.Library := ⟨s,#[a,b],#[]⟩
  let choices := (List.range 225).map fun k => (k%3,k/3%5,k/15%5,k/75%3)
  IO.println "first,sets,layouts,valid,optimal,peak"
  for i in [:6] do
    let mut valid := 0
    let mut optimal := 0
    let mut peak := 0
    for id in [:216] do
      let x := id%6
      let y := id/6%6
      let z := id/36
      let xs := [Need.mk 0 i,⟨1,x⟩,⟨0,y⟩,⟨1,z⟩]
      let mut best := 999
      let mut ties := 0
      for (p,q,r,t) in choices do
        let ok := [i,y].all (fun k => min 2 k ≤ p && min 4 k ≤ q) &&
          [x,z].all (fun k => min 4 k ≤ r && min 2 k ≤ t)
        unless ok do continue
        valid := valid+1
        let value := p+q+r+t
        if value < best then
          best := value
          ties := 1
        else if value == best then ties := ties+1
      unless best == footprint l xs && ties == 1 do throw <| IO.userError "minimal"
      optimal := optimal+ties
      peak := max peak best
    IO.println s!"{i},216,{216*225},{valid},{optimal},{peak}"

end Experiments.MHMinStudy
