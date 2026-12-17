import RCompress.Formats.Shared.Search.OptionalMinimum

namespace Experiments.LWScoreStudy

open RCompress Brotli Shared Shared.Search

def run : IO Unit := do
  IO.println "count,rows,empty,firstMinimum,ordered"
  for n in [0,1,2,4,16,64,128,255] do
    let mut empty := 0
    let mut head := 0
    for i in [:512] do
      let f := fun j => if (i+j*j)%13 < i%14 then some ((i*17+23*j)%97) else none
      let ranks := List.range n
      let candidate := reduce ranks f
      let expected := (ranks.filterMap f).min?
      unless candidate == expected && reduce ranks.reverse f == candidate do
        throw <| IO.userError "minimum"
      if candidate.isNone then empty := empty+1
      else if candidate == f 0 then head := head+1
    IO.println s!"{n},512,{empty},{head},true"

end Experiments.LWScoreStudy
