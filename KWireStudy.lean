import RCompress.Formats.Container.DirectoryWitness

open RCompress RCompress.Container RCompress.Container.Stream.Pressure.Fill

namespace KWireStudy

def run (c : Convention) (n : Nat) : IO Unit := do
  let xs := wire c n
  let some f := Frame.parse xs | throw <| IO.userError "wire"
  let count := later n+1
  let some d := f.entries[count]? | throw <| IO.userError "missing"
  let some e := f.entries[count+1]? | throw <| IO.userError "no tail"
  let sum := (f.chunks.map Chunk.size).sum
  let largest := (f.chunks.map Chunk.payloadSize).foldl max 0
  unless f == frame c n && xs.length == 5+sum && d.offset == pos n &&
      e.offset == pos n+(9+n) && d.chunk.lengthField.length == 9 &&
      largest == n && e.offset+e.chunk.size == xs.length do
    throw <| IO.userError "locations"
  IO.println s!"{c == .ordering},{n},{count},{d.offset},{e.offset},{e.chunk.payloadSize},{xs.length}"

end KWireStudy

def main : IO Unit := do
  IO.println "ordering,cap,count,dir_start,footer_start,footer_payload,wire"
  for c in [Convention.main,.ordering] do
    for n in [8:131] do KWireStudy.run c n
    for n in [670,671,672,690,691,692,1024,16383,16384,16385,32768] do
      KWireStudy.run c n
