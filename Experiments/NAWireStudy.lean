import RCompress.Formats.Zlib.Preset.ExampleClasses

namespace Experiments.NAWireStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

def run : IO Unit := do
  let digit := fun i : Nat => Char.ofNat (if i < 10 then i+48 else i+87)
  let hex := fun x : Bytes =>
    String.ofList (x.flatMap fun b => [digit (b.toNat/16),digit (b.toNat%16)])
  IO.println "cinfo,flags,case,prefixHex,count99,wireHex,expectedHex"
  for info in [:8] do
    for flags in [:256] do
      let some (h,[]) := Zlib.Header.read [UInt8.ofNat (16*info+8),UInt8.ofNat flags] | continue
      if !h.preset then continue
      let frame := Preset.echo h [1,2,1]
      let bodies : List Bytes := [[1,2,1],[2,0,2]]
      for d in bodies do
        unless Zlib.decode (some d) 3 frame == some d && Preset.echo h d == frame do
          throw <| IO.userError "echo"
        IO.println s!"{info},{flags},paired,{hex d},{0},{hex frame},{hex d}"
      let t := h.window-1
      let d : Bytes := [1,2,1] ++ List.replicate t 99
      let e : Bytes := [2,0,2] ++ List.replicate t 99
      let some body := Preset.separate h 3 d e | throw <| IO.userError "separation"
      let wire := h.bytes++body
      let some out := Zlib.decode (some d) 3 wire | throw <| IO.userError "output"
      unless (Zlib.decode (some e) 3 wire).isNone do throw <| IO.userError "wrong"
      IO.println s!"{info},{flags},last,010201,{t},{hex wire},{hex out}"

end Experiments.NAWireStudy
