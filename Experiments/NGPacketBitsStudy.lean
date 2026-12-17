import RCompress.Algorithms.Checkpoint.Variable.PacketShape

namespace Experiments.NGPacketBitsStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint RCompress.LZ.Checkpoint.Variable

def run : IO Unit := do
  IO.println "window,reach,packets,bits,bodyBytes,flagBits,implicitFlags"
  for w in [0,1,2,4,8,16,64,256] do
    let p := Limits.mk w 1 258
    for r in ([0,1,2,w/2,w-1,w,w+1] : List Nat).eraseDups do
      let mut count := 0
      let mut bits := 0
      let mut bytes := 0
      let mut flags := 0
      for n in [0,1,3,7,w,w+1] do
        let h := List.replicate n (0 : UInt8)
        for ts in [[],[Token.lit 0],[Token.copy w 1],[Token.copy 0 3],
            [Token.copy 1 3,Token.copy 3 7],[Token.lit 1,Token.copy 1 7]] do
          for k in [0,1,3,4,8,16] do
            let z := save p r k ts h
            let flag := marker p r k ts
            let cost := allBits p r k ts
            unless 8*z.body.length+(if flag then 1 else 0) == cost && (flag || !z.tagged) do
              throw <| IO.userError "flag"
            count := count+1
            bits := bits+cost
            bytes := bytes+z.body.length
            if flag then flags := flags+1
      IO.println s!"{w},{r},{count},{bits},{bytes},{flags},{count-flags}"

end Experiments.NGPacketBitsStudy
