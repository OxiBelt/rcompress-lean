import RCompress.Formats.Brotli.Segmentation.VectorWords

namespace Experiments.MDVectorStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Lane

def run : IO Unit := do
  IO.println "operation,mode,leader,length,reads,extra,changed"
  for (op,k) in [Rewrite.ferment,.shift 1,.shift 32768].zipIdx do
    for every in [false,true] do
      for lead in ([65,97,128,192,224,240,248] : List UInt8) do
        for n in [0,1,2,3,4,5,8,16,28,30,31] do
          let xs := List.replicate n lead
          let marks := (flags op 0 xs).toArray
          let a := Lane.render op every xs.toArray marks
          let direct := applyUnits op every xs
          let charge := Lane.reads op xs
          unless a == direct && n ≤ charge && charge ≤ 4*n do throw <| IO.userError "lanes"
          let diff := (a.zip xs).countP fun (x,y) => x != y
          IO.println s!"{k},{every},{lead.toNat},{n},{charge},{charge-n},{diff}"

end Experiments.MDVectorStudy
