import RCompress.Formats.Deflate.Coupled.NibblePalette

open RCompress Deflate Deflate.Dynamic Deflate.Coupled.Nibble

def main : IO Unit := do
  IO.println "start,residual,fields,runs,commands,overhead,bytes"
  for a in List.finRange 242 do
    let t := tier a
    let rs := commands a
    let c := Script.price t.meta rs
    let h := 3+(fields a).length
    unless c == t.charge && h == 8*t.bytes &&
        Script.applyRuns t.meta none rs == some (widths a++[0]) do
      throw <| IO.userError s!"header {a.val}"
    IO.println s!"{a.val},{residual a},{t.fields.length},{rs.length},{c},{h},{t.bytes}"
