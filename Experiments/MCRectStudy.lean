import RCompress.Formats.Brotli.Segmentation.StateRectangle

namespace Experiments.MCRectStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Joint

def run : IO Unit := do
  IO.println "classA,classB,shift,ferment,pairs,packed"
  let kinds := fun n => [Segment.collision n,fun i => !Segment.collision n i,fun _ => true,
    fun i => i%7 == 0,fun i => i == turn n 0]
  for (x,i) in (kinds 4).zipIdx do
    for (y,j) in (kinds 3).zipIdx do
      let a := (List.range 256).filter x
      let b := (List.range 27).filter y
      let set := Joint.box x y
      let expected := a.flatMap fun q => b.map (Joint.join q)
      unless support Joint.cap set == expected && Joint.pop 13 set == a.length*b.length do
        throw <| IO.userError "product"
      IO.println s!"{i},{j},{a.length},{b.length},{expected.length},{Joint.pop 13 set}"

end Experiments.MCRectStudy
