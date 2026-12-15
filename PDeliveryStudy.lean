import RCompress.Algorithms.Waves.ParserReplay

open RCompress LZ LZ.Wave Joint

namespace PDeliveryStudy

def test (v : Bytes) (id w : Nat) : IO Unit := do
  let h : Bytes := [0,1,1,0,2,2]
  let j : Work := ⟨⟨128,3,16⟩,h,v,31,12,w,32⟩
  let rows := j.solve StateExample.tariff
  let expected := (Adler.digest v,CRC.digest v,v.length%(2^32))
  let mut tokens := 0
  let mut issues := 0
  let mut peak := 0
  for x in rows do
    let tasks := x.tasks w j.cap
    let check := x.replay Work.checkStep w j.cap h (Adler.start,CRC.init,0)
    unless check.map Work.values == some expected && (x.replay Rebase.Buffer.prepend w j.cap h []).map
        List.reverse == some v && tasks.length == x.price.2 && x.code.tags.length == x.tokens.length &&
        Rebase.Buffer.lag tasks < w do throw <| IO.userError "delivery"
    tokens := tokens+x.tokens.length
    issues := issues+tasks.length
    peak := max peak (Rebase.Buffer.lag tasks)
  IO.println s!"{id},{w},{rows.length},{tokens},{issues},{peak},{expected.1},{expected.2.1}"

end PDeliveryStudy

def main : IO Unit := do
  IO.println "case,width,labels,tokens,tasks,max_pending,adler32,crc32"
  let data : List Bytes := [[],[0,1,1,0],[1,0,1,0,1,0],"123456789".toUTF8.data.toList,
    List.replicate 65 1,(List.range 96).map (fun i => UInt8.ofNat ((i*i+i/11)%4))]
  for (v,id) in data.zipIdx do
    for w in [1,2,3,4,8,16,32] do PDeliveryStudy.test v id w
