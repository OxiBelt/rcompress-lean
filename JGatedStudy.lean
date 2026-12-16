import RCompress.Formats.Deflate.Learned.LearnedEarly
import RCompress.Algorithms.Waves.PriceGate

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned

def main : IO Unit := do
  let v : Bytes := [0,0,0,0,1,1,1,1,1,0,0]
  let r : Learned.Request := ⟨[0,1],v,13,4,4,12⟩
  let a := r.work.restricted
  let n := a.input.size
  let books := [trained [],trained [.lit 0,.lit 1,.copy 1 3],Learned.dense]
  IO.println "book,position,all,accepted,removed"
  for (b,id) in books.zipIdx do
    let g := b.tariff r
    let rows := Joint.build g a 4 12 v.length
    let read := Joint.fetch n rows
    for i in [2:n] do
      let baseline := Joint.expand g a 4 12 i read
      let gated := Joint.expand (guardTariff b r) a 4 12 i (Gate.thin b.enabled read)
      unless gated == baseline.filter (Gate.test b.enabled) do throw <| IO.userError "order"
      IO.println s!"{id},{i},{baseline.length},{gated.length},{baseline.length-gated.length}"
