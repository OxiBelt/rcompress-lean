import RCompress.Algorithms.Checkpoint.Variable.LengthInterval

namespace Experiments.NGOffsetStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint RCompress.LZ.Checkpoint.Variable

def run : IO Unit := do
  IO.println "minimum,extra,bytes,lower,exclusiveUpper,zero,all255"
  for s in [0,1,2,3,7,15] do
    for d in [0,1,2,3,7,16] do
      let n := s+d
      let lo := offset s d
      let hi := Variable.count s d
      let a := number s (List.replicate n 0)
      let b := number s (List.replicate n 255)
      unless a == lo && b+1 == hi && hi-lo == 256^n do throw <| IO.userError "interval"
      IO.println s!"{s},{d},{n},{lo},{hi},{a},{b}"

end Experiments.NGOffsetStudy
