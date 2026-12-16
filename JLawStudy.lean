import RCompress.Formats.Deflate.Learned.LearnedStability

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "preset,model,requests,nonempty,prices,byte_sum"
  let models := [trained [],trained [.lit 0,.lit 1,.copy 1 3],
    trained [.lit 1,.lit 0,.copy 2 3,.copy 3 5],Learned.dense]
  for h in [[],[0,1],[0,0,0,1]] do
    for (b,id) in models.zipIdx do
      let mut live := 0
      let mut all := 0
      let mut bytes := 0
      for i in [:128] do
        let v := (List.range 10).map fun j => UInt8.ofNat (i/2^(j%7)%2)
        let r : Learned.Request := ⟨h,v,11,i%6,1+i%8,i%11⟩
        let xs := early b r
        let ys := baseline b r
        unless xs == ys do throw <| IO.userError "tie drift"
        if !xs.isEmpty then live := live+1
        all := all+xs.length
        for x in xs do
          let raw := b.raw x.tokens
          unless raw.length == (x.price.1+7)/8 &&
              readStream .complete 32768 h 10 raw == some (v,[]) do
            throw <| IO.userError "size"
          bytes := bytes+raw.length
      IO.println s!"{h.length},{id},128,{live},{all},{bytes}"
