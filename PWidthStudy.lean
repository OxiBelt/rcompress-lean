import RCompress.Formats.Container.PaddingSize

open RCompress RCompress.Container Container.Pad Container.SelfSize

def main : IO Unit := do
  IO.println "scale,span,selected,payload,shortest,feasible,compact_solutions,materialized"
  for j in List.range 10 do
    let limit := 2^63+8
    let mid := min limit (128^j+j)
    for n in List.range' (mid-3) 7 do
      if n == 0 || n > limit then continue
      let k := Pad.widthFor n
      let size := Pad.payload n
      let all := (List.range' 1 9).filter (fun w => w ≤ n && n-w < 128^w)
      let exact := all.filter fun w => width (n-w) == w
      let bytes := Pad.field k size
      let tail : Bytes := [0x81,0]
      unless all.head? == some k && k+size == n &&
          Wire.Varint.read 9 (bytes++tail) == some (size,k,tail) &&
          (exact.isEmpty == (n == 128^j+j && 1 ≤ j && j ≤ 8)) &&
          exact.length ≤ 1 do throw <| IO.userError "width"
      let small := decide (n ≤ 17000)
      if small then
        let raw := Pad.put n
        unless raw.length == n && Chunk.parser.run (raw++tail) == some (Pad.chunk n,n,tail) &&
            (raw == Chunk.put (.padding size)) == !exact.isEmpty do
          throw <| IO.userError "payload"
      IO.println s!"{j},{n},{k},{size},{width size},{all.length},{exact.length},{small}"
