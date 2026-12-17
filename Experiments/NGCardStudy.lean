import RCompress.Algorithms.Checkpoint.Variable.LengthBits

namespace Experiments.NGCardStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint RCompress.LZ.Checkpoint.Variable

def run : IO Unit := do
  IO.println "minimum,maximum,bits,extraBit,lowerLengths,freeLabels"
  for s in [0,1,2,3,4,7,8,15,16] do
    for d in [0,1,2,3,4,7,8,15,16] do
      let size := Variable.count s d
      let b := Variable.width s d
      let largest := radix (s+d)
      unless 255*size+radix s == radix (s+d+1) && size ≤ 2^b &&
          (b == 0 || 2^(b-1) < size) do throw <| IO.userError "minimum bits"
      IO.println s!"{s},{s+d},{b},{b-8*(s+d)},{size-largest},{2^b-size}"

end Experiments.NGCardStudy
