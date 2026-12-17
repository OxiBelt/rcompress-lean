import RCompress.Formats.Brotli.Segmentation.WholeDigitPass

namespace Experiments.MCVecStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Joint

def run : IO Unit := do
  IO.println "pattern,source,shift,ferment,images,ratioDenominator"
  let all := List.range Joint.cap
  let xs := [all,[],all.filter (fun i => i/27%2 == 0),all.filter (fun i => i%27 == 21),
    all.filter (fun i => i*i%101 < 7),[0,27*228+21,6911]]
  for (indices,i) in xs.zipIdx do
    let m := Graph.gather indices fun j => 2^j
    for a in Joint.alphabet do
      let next := Joint.move a m
      let direct := Graph.gather indices (fun j => 2^(Joint.transform a j))
      unless next == direct && next >>> Joint.cap == 0 do throw <| IO.userError "both"
      IO.println s!"{i},{indices.length},{a.1},{a.2},{(support Joint.cap next).length},{Joint.cap}"

end Experiments.MCVecStudy
