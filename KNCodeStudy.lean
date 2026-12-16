import RCompress.Formats.Deflate.Coupled.NibbleHeader

open RCompress Deflate Deflate.Dynamic Deflate.Coupled.Nibble

def main : IO Unit := do
  IO.println "start,bytes,words,followers,short_by_one"
  for a in List.finRange 242 do
    let h := fields a
    let followers : Wire.Bits := [true,false,false,true]
    let some (m,tail) := readMeta .complete (h++followers)
      | throw <| IO.userError "meta"
    let some (ws,rest) := readWidths m.alphabet none (m.literals+m.distances) tail
      | throw <| IO.userError "symbols"
    unless ws == widths a++[0] && rest == followers do throw <| IO.userError "widths"
    let some (m',less) := readMeta .complete (h.take (h.length-1))
      | throw <| IO.userError "truncated metadata"
    unless (readWidths m'.alphabet none 258 less).isNone do throw <| IO.userError "short"
    IO.println s!"{a.val},{(tier a).bytes},{ws.length},{rest.length},false"
