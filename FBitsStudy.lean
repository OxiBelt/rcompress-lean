import RCompress.Formats.Deflate.JointBits

open RCompress LZ LZ.Wave Joint Deflate Deflate.JointFixed Wire

namespace FBitsStudy

def check (id : Nat) (v : Bytes) (w : Nat) : IO Unit := do
  let r := Request.full [] v 23 w 32768
  let pool := r.solutions .token
  let optimum := fixedBits (LZ.best limits [] v fixedBits)
  unless (pool.map fun x => x.price.1).min? == some optimum do throw <| IO.userError "minimum"
  let mut cases := 0
  let mut changed := 0
  let mut checked := 0
  for x in pool do
    let bs := low 3 3 ++ body fixedLL fixedD x.tokens
    let unused := padding bs.length
    unless bs.length == x.price.1 do throw <| IO.userError "charge"
    for pad in [:2^unused] do
      let bytes := pack (bs ++ low unused pad)
      unless bytes.length == (x.price.1+7)/8 && inflateFixed [] v.length bytes == some v do
        throw <| IO.userError "padding"
      if bytes != JointFixed.write x then changed := changed+1
      cases := cases+1
    checked := checked+1
  IO.println s!"{id},{w},{optimum},{checked},{cases},{changed}"

end FBitsStudy

def main : IO Unit := do
  IO.println "case,width,minimum_bits,solutions,all_paddings,noncanonical"
  let data : List Bytes := [[],[143],[144],[143,144,255],Joint.Standalone.bytes,
    List.replicate 8 7,[1,2,3,1,2,3,1,2,3],[1,1,2,1,1,1,1,2,1]]
  for (v,id) in data.zipIdx do
    for w in [2,3,4,8] do FBitsStudy.check id v w
