import RCompress.Algorithms.Checkpoint.CheckpointSharp

namespace Experiments.NFSharpStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint

def run : IO Unit := do
  IO.println "window,source,farthest,cases,attained,copiesOverlapping,largestKey"
  for w in [1,2,3,8,16,31,128,256,512,32768] do
    for n in ([1,2,3,7,w/2+1,w,w+1,2*w] : List Nat).eraseDups do
      let d := min w n
      let mut count := 0
      let mut overlap := 0
      let mut peak := 0
      for r in ([0,1,w/2,d-1,d,w-1,w] : List Nat).eraseDups do
        for m in [3,4,8,16,31,64,258] do
          let len := (addresses n r [Token.copy d m]).length
          unless len == min d (max r m) do throw <| IO.userError "capacity witness"
          count := count+1
          if d < m then overlap := overlap+1
          peak := max peak len
      IO.println s!"{w},{n},{d},{count},{count},{overlap},{peak}"

end Experiments.NFSharpStudy
