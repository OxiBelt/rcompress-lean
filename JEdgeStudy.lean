import RCompress.Formats.Deflate.Learned.LearnedEarly
import RCompress.Algorithms.Waves.GuardedEdges

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned

def main : IO Unit := do
  let v : Bytes := [0,0,0,0,1,1,1,1,1,0,0]
  let r : Learned.Request := ⟨[0,1],v,13,4,4,12⟩
  let a := r.work.restricted
  let n := a.input.size
  let books := [trained [],trained [.lit 0,.lit 1,.copy 1 3],Learned.dense]
  IO.println "book,position,edges,eligible,suffix_visits,after"
  for (b,id) in books.zipIdx do
    let g := b.tariff r
    let rows := Joint.build g a 4 12 v.length
    let read := Joint.fetch n rows
    for i in [2:n] do
      let xs := a.edges i
      let ys := xs.filter b.enabled
      let old := Joint.expand (guardTariff b r) a 4 12 i read
      let new := ys.flatMap (proposals g 4 12 i read)
      let visit := Gate.visits 12 i read
      unless old == new && visit ys ≤ visit xs do throw <| IO.userError "proposal"
      IO.println s!"{id},{i},{xs.length},{ys.length},{visit xs},{visit ys}"
