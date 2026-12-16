import RCompress.Formats.Deflate.Learned.LearnedEarly
import RCompress.Algorithms.Waves.GuardedRing

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "book,width,queries,nonempty,prices,changed_order_or_witness"
  let v := List.replicate 6 (0 : UInt8)
  for (b,k) in [trained [],trained [.lit 0,.lit 1,.copy 1 3,.copy 2 4,.copy 4 5],Learned.dense].zipIdx do
    for w in [1,2,4,8] do
      let mut all := 0
      let mut changed := 0
      let mut live := 0
      for i in [:128] do
        let src := (List.range 10).map fun j => UInt8.ofNat (i/2^(j%7)%2)
        let r : Learned.Request := ⟨v,src,1+i%7,i%11,w,i%13⟩
        let j := r.work
        let g := b.tariff r
        let t := Test.flat (b.rate r) b.fixed
        let full := Gate.run j (Gate.full g b.enabled j.restricted w j.cap)
        let pick := Gate.run j (Gate.prune t b.enabled j.restricted w j.cap)
        let xs := full.map Solution.price
        let ys := pick.map Solution.price
        unless full == early b r && xs.length == ys.length && xs.all ys.contains do
          throw <| IO.userError "ring"
        if !ys.isEmpty then live := live+1
        if full != pick then changed := changed+1
        all := all+ys.length
      IO.println s!"{k},{w},128,{live},{all},{changed}"
