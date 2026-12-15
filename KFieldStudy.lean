import RCompress.Formats.Container.PackedPeak

open RCompress RCompress.Container RCompress.Container.Stream Wire

namespace KFieldStudy

def check (s : Brotli.Standard) (len w : Nat) (extended : Bool) : IO Unit := do
  let piece := Store.piece (List.replicate len 65)
  let field := Varint.Stream.Terminal.expand w piece.put.length
  let bytes := field++piece.put
  let handler := Extraction.driver {} s 1024
  let some q := handler.beginFrame (Convention.main.encode extended)
    | throw <| IO.userError "flags"
  let start : Route.Position := (5,q)
  let d := Packed.consumer {} s 1024 1024
  let some (c,_,[]) := Chunk.parser.run bytes | throw <| IO.userError "chunk"
  let some t := advance handler.push start c | throw <| IO.userError "step"
  let some finish := d.finish (.boundary start) bytes | throw <| IO.userError "packed"
  let incoming := Pressure.owed start
  let outgoing := Pressure.owed t
  let openRight := Occupancy.before d Pressure.packed (.boundary start) bytes
  let actual := Occupancy.peak d Pressure.packed (.boundary start) bytes
  unless actual == Pressure.localPeak incoming outgoing c &&
      outgoing == Pressure.owed finish && outgoing == (if extended then w+3 else 0) &&
      openRight == len+2 && c.lengthField == field do
    throw <| IO.userError "charge"
  IO.println s!"{len},{w},{extended},{incoming},{openRight},{outgoing},{actual}"

end KFieldStudy

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "tables"
  IO.println "raw_payload,width,extended,before,interior,after,peak"
  for n in [0,1,2,5,10,11,65,124,125,256] do
    for w in [1:10] do
      if n+3 < 128^w then
        for ext in [true,false] do KFieldStudy.check s n w ext
