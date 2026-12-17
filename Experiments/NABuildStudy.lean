import RCompress.Formats.Zlib.Preset.SeparatorWriter

namespace Experiments.NABuildStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

def run : IO Unit := do
  IO.println "case,common,credit,dictA,dictB,offered,bytes,acceptA,acceptB"
  let h := Zlib.Header.make 0 true
  for i in [0,1,2,15,16,255,4095,4096,32767,32768] do
    let x : Bytes := List.replicate i 99
    let y := List.replicate Adler.modulus (0:UInt8) ++ x
    let u := [1,2,1] ++ x
    let v := [2,0,2] ++ x
    for ((a,b),kind) in [(x,y),(y,x),(u,v),(u,u),(x,u)].zipIdx do
      for k in [2,3] do
        let sol := Preset.separate h k a b
        let expected := ((Preset.compare a b).first h.window k).map (·+10)
        unless (sol.map (fun m => m.length+2)) == expected do throw <| IO.userError "length"
        let file := h.bytes ++ sol.getD []
        let first := Zlib.decode (some a) k file
        let other := Zlib.decode (some b) k file
        unless sol.isSome == (first != other) do throw <| IO.userError "direction"
        IO.println s!"{kind},{i},{k},{a.length},{b.length},{sol.isSome},{expected.getD 0},{first.isSome},{other.isSome}"

end Experiments.NABuildStudy
