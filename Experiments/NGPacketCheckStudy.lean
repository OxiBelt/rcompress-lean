import RCompress.Algorithms.Checkpoint.Variable.PacketBits

namespace Experiments.NGPacketCheckStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint RCompress.LZ.Checkpoint.Variable

def run : IO Unit := do
  IO.println "window,reach,roundTrips,totalBits,flagBits,rejectedExtensions,rejectedTruncations"
  for w in [0,1,2,4,8,16,32,64] do
    let p := Limits.mk w 1 8
    for r in ([0,1,2,w/2,w-1,w,w+1] : List Nat).eraseDups do
      let mut count := 0
      let mut bits := 0
      let mut flags := 0
      let mut short := 0
      for n in [0,1,2,w/2,w-1,w,w+1] do
        let h := (List.range n).map (fun i => (i*23+n).toUInt8)
        for ts in [[],[Token.lit 0],[Token.copy w 1],[Token.copy 0 3],
            [Token.copy 1 1,Token.copy 3 7],[Token.lit 1,Token.copy 1 7]] do
          for k in [0,1,3,4,8,16] do
            let bs := Variable.encode p r k ts h
            let some out := Variable.read p r k ts bs | throw <| IO.userError "round trip"
            let actual := Checkpoint.stream p r h k ts
            unless response out == response actual && out.toOption == actual.toOption &&
                (Variable.read p r k ts (true::bs)).isNone do throw <| IO.userError "representation"
            if !bs.isEmpty then
              unless (Variable.read p r k ts bs.tail).isNone do throw <| IO.userError "truncation"
              short := short+1
            count := count+1
            bits := bits+bs.length
            if marker p r k ts then flags := flags+1
      IO.println s!"{w},{r},{count},{bits},{flags},{count},{short}"

end Experiments.NGPacketCheckStudy
