import RCompress.Formats.Deflate.Learned.LearnedMask

open RCompress LZ Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "book,budget,span,bytes,mask_trials,collisions"
  let models := [trained [],trained [.lit 0],trained [.copy 2 3],trained [.copy 1 5,.copy 3 17],
    trained [.lit 0,.copy 11 21,.copy 17 258],Learned.dense]
  for (b,k) in models.zipIdx do
    for cap in [0,1,2,4,16,258] do
      let sizes := Reach.sizes b cap
      let limit := Reach.radius b cap
      let mask := Reach.mask b cap
      let mut meets := 0
      for i in [:1024] do
        let bits := if i < 260 then 2^i else (i*37+17)*2^(i%251)
        let cross := (mask &&& bits) != 0
        let oracle := sizes.any fun j => bits.testBit (j-1)
        unless cross == oracle && mask < 2^limit do throw <| IO.userError "mask"
        if cross then meets := meets+1
      IO.println s!"{k},{cap},{limit},{(limit+7)/8},1024,{meets}"
