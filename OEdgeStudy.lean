import RCompress.Formats.Container.PlacementCascade

open RCompress RCompress.Container Placement Trade Trade.Examples

namespace OEdgeStudy

def check (spec : Brotli.Standard) (wide early : Bool) : IO Archive := do
  let s := position wide early
  let some bytes := s.emit {} | throw <| IO.userError "selection"
  let some d := s.pick | throw <| IO.userError "directory"
  let x := (Chunk.put (.directory d)).length
  let c := measured s {} d
  let some result := extract {} spec 0 bytes | throw <| IO.userError "archive"
  let target := optimum wide early
  let template := s.template
  for y in [96:161] do
    unless normalized wide early y == (Chunk.put (.directory (shifted template y))).length do
      throw <| IO.userError "normalized model"
  unless x == target && s.pos == (if wide then 68 else 64) - (if early then 4 else 0) &&
      c == estimate s x && result.visible == List.replicate 18 ([] : Bytes) &&
      result.notes.map Note.kind == [.metadata,.repeated false] &&
      result.notes.all (fun z => z.fields.isEmpty) do throw <| IO.userError "contents"
  let cut := c.available
  unless Stream.parse [bytes.take cut,bytes.drop cut] == some (s.file {} d) do
    throw <| IO.userError "resume at directory end"
  IO.println s!"{wide},{early},{s.pos},{x},{payload d},{c.available},{c.bytes},{c.queue},{result.visible.length},{result.notes.length}"
  return result

end OEdgeStudy

def main : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "tables"
  IO.println "third_threshold,early,position,span,payload,available,file,queue,resources,notes"
  for wide in [false,true] do
    let a ← OEdgeStudy.check std wide true
    let b ← OEdgeStudy.check std wide false
    unless a.visible == b.visible && a.notes.map (fun n => (n.kind,n.fields)) ==
        b.notes.map (fun n => (n.kind,n.fields)) do throw <| IO.userError "logical result"
