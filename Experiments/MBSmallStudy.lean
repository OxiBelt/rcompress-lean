import RCompress.Formats.Brotli.Segmentation.FermentCensus

namespace Experiments.MBSmallStudy

open RCompress Brotli Brotli.Segment

def run : IO Unit := do
  IO.println "code,a,b,c,collision,rotation,shortest,available"
  for i in [:27] do
    let enabled := (List.range 10).filter fun k => ((graph 3).layer k).testBit i
    let rot := (List.range 3).find? fun j => turn 3 j == i
    let first := enabled.head?
    unless first.isSome == (algebra 3).contains i &&
        (!first.isSome || first.getD 10 ≤ 5) do throw <| IO.userError "size"
    let samples := String.intercalate "+" (enabled.map toString)
    IO.println s!"{i},{digit 3 i 0},{digit 3 i 1},{digit 3 i 2},{collision 3 i},{rot.getD 3},{first.getD 10},{samples}"

end Experiments.MBSmallStudy
