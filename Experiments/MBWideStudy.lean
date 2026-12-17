import RCompress.Formats.Brotli.Segmentation.ShiftCensus

namespace Experiments.MBWideStudy

open RCompress Brotli Brotli.Segment

def run : IO Unit := do
  let mut masks := #[]
  let g := graph 4
  let mut state := g.layer 0
  for _ in [:17] do
    masks := masks.push state
    state := g.advance state
  IO.println "code,a,b,c,d,collision,rotation,shortest,available"
  for i in [:256] do
    let enabled := (List.range masks.size).filter fun k => masks[k]!.testBit i
    let rot := (List.range 4).find? fun j => turn 4 j == i
    let first := enabled.head?
    unless first.isSome == (algebra 4).contains i &&
        (!first.isSome || first.getD 17 ≤ 9) do throw <| IO.userError "size"
    let samples := String.intercalate "+" (enabled.map toString)
    IO.println s!"{i},{digit 4 i 0},{digit 4 i 1},{digit 4 i 2},{digit 4 i 3},{collision 4 i},{rot.getD 4},{first.getD 17},{samples}"

end Experiments.MBWideStudy
