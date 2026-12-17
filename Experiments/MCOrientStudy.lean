import RCompress.Formats.Brotli.Segmentation.CyclicOrder

namespace Experiments.MCOrientStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Joint

def run : IO Unit := do
  let complete := Joint.globalMask
  let sing := Joint.interior
  IO.println "shift,descents,cyclic,singular,partners,exceptions,isRotation"
  for s in [:256] do
    let all := (List.range 27).filter (fun f => complete.testBit (Joint.join s f))
    let common := (List.range 27).filter (fun f => sing.testBit (Joint.join s f))
    let rotation := Joint.rotation 4 s
    unless all.length == common.length + (if cyclic s then 3 else 0) &&
        common.length == (if collision 4 s then 21 else 0) do
      throw <| IO.userError "orientation"
    IO.println s!"{s},{descents s},{cyclic s},{collision 4 s},{all.length},{all.length-common.length},{rotation}"

end Experiments.MCOrientStudy
