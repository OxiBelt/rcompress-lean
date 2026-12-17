import RCompress.Algorithms.Seeds.BorrowedCases

namespace Experiments.NEMeasureStudy

open RCompress RCompress.LZ RCompress.LZ.Seed

def run : IO Unit := do
  IO.println "window,prior,packets,packetBytes,totalOutput,left,peakPacket,lastStored"
  for w in [1,3,8,16,256,4096,32768] do
    for n in [0,1,17,511] do
      for packets in [0,1,2,7,31] do
        for bytes in [0,1,4,16,128] do
          let chunk := if bytes = 0 then [] else if bytes = 1 then [Token.lit 88]
            else [Token.lit 77,Token.copy 1 (bytes-1)]
          let chunks := [] :: List.replicate packets chunk ++ [[]]
          let s := compact w (Array.replicate n 33)
          let k := packets*bytes+7
          let .ok (ys,last,left) := segments Tape.splitEngine ⟨w,3,258⟩ s.base k chunks
            | throw <| IO.userError "shaped packets"
          let len := ys.map List.length
          let peak := len.foldl max 0
          unless len == sizes chunks && peak ≤ bytes && len.sum+left == k &&
              last.cells.size == min w (n+len.sum) do throw <| IO.userError "packet envelope"
          IO.println s!"{w},{n},{chunks.length},{bytes},{len.sum},{left},{peak},{last.cells.size}"

end Experiments.NEMeasureStudy
