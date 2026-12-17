import RCompress.Algorithms.Reservation.GrowingCommit

namespace Experiments.OACommitStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth

def run : IO Unit := do
  IO.println "window,dict,attempts,history,shared,word,rejected,updates"
  let some std := standard | throw <| IO.userError "dictionary"
  for w in [0,1,2,4,8,31,1024] do
    for size in [0,3,17] do
      let dict := (List.range size).map (fun k => UInt8.ofNat (171+k)) |>.toArray
      let e : Environment := ⟨std.context,{ordinary std with lz := dict},w,true⟩
      let mut attempts := 0
      let mut localCount := 0
      let mut shared := 0
      let mut word := 0
      let mut reject := 0
      let mut fresh := 0
      for n in [0,1,3,7,16,67] do
        let xs := (List.range n).map fun i => UInt8.ofNat (i+1)
        let a := Buffer.Batch.push (Buffer.create (Strategy.minimax.plan (capacity e))) xs.toArray
        let b : Bank := ⟨⟨a.ring,#[71,72]⟩,n,{}⟩
        let h := b.recover xs
        let m := min w h.bytes.size
        for tag in [0,4,16] do
          for d in [0,1,2,m,m+1,m+size,m+size+1,m+size+2] do
            for len in [2,4,7,32] do
              for k in [3,32] do
                let v : Reference := ⟨tag,d,len,0⟩
                let effect := Resume.checkCopy e b.size v k
                let actual := effect.map fun f => (b.commit e f).recover xs
                unless actual == Brotli.copy e h v k do throw <| IO.userError "effect"
                if let some y := actual then
                  if y.recent != h.recent then fresh := fresh+1
                match effect with
                | some (.history _) => localCount := localCount+1
                | some (.shared ..) => shared := shared+1
                | some (.word _) => word := word+1
                | none => reject := reject+1
                | _ => throw <| IO.userError "effect kind"
                attempts := attempts+1
      IO.println s!"{w},{size},{attempts},{localCount},{shared},{word},{reject},{fresh}"

end Experiments.OACommitStudy
