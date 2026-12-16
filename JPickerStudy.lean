import RCompress.Formats.Deflate.Learned.LearnedEarly
import RCompress.Algorithms.Waves.GuardedSelector

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned

def main : IO Unit := do
  let v : Bytes := List.replicate 12 0
  IO.println "model,width,budget,admitted,eligible,retained,reference"
  for (b,k) in [trained [],trained [.lit 0,.copy 1 3,.copy 2 4,.copy 4 5],Learned.dense].zipIdx do
    for w in [1,4,8] do
      for cap in [0,1,3,16] do
        let r : Learned.Request := ⟨v,v,1,12,w,cap⟩
        let g := b.tariff r
        let a := r.work.restricted
        let test := Test.flat (b.rate r) b.fixed
        let full := Gate.full g b.enabled a w cap
        let pick := Gate.prune test b.enabled a w cap
        let read := Joint.fetch a.input.size (Joint.build g a w cap v.length)
        let mut entry := 0
        let mut all := 0
        let mut top := 0
        let mut ref := 0
        for i in [12:24] do
          let xs := admitted a cap i
          let ys := full.edges i
          let zs := pick.edges i
          unless pick.expand i read == pick.restore.expand i read &&
              ys.length ≤ xs.length && zs.length ≤ ys.length &&
              ys.all (fun t => zs.any (fun u => test.usable w cap u t)) do
            throw <| IO.userError "selection"
          entry := entry+xs.length
          all := all+ys.length
          top := top+zs.length
          ref := ref+(pick.restore.edges i).length
        IO.println s!"{k},{w},{cap},{entry},{all},{top},{ref}"
