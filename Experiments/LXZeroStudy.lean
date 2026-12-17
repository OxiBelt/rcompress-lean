import RCompress.Formats.Shared.Search.OmissionShortcut

namespace Experiments.LXZeroStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Length

def run : IO Unit := do
  IO.println "words,omit,first,baseLengths,rows,slot"
  let rs : List Row := [(0,211),(0,254),(0,3),(0,41)]
  for size in [0,1,2,8,128,2048,32768] do
    for last in [4,6,9] do
      for fromFront in [true,false] do
        let f := Family.fixed (if fromFront then .omitFirst last else .omitLast last)
        let slot := collapsed size rs
        for n in [4:last+1] do
          let b : Bank := ⟨size,fun i => List.replicate n (UInt8.ofNat i)⟩
          unless product b f rs [] == slot && slot ==
              (if size == 0 then none else some (size*3)) do throw <| IO.userError "empty"
        IO.println s!"{size},{last},{fromFront},{last-3},{rs.length},{slot.map toString |>.getD "-"}"

end Experiments.LXZeroStudy
