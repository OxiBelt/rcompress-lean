import RCompress.Formats.Container.ChunkFold

open RCompress RCompress.Wire RCompress.Container RCompress.Container.Stream
open RCompress.Container.Stream.Runs

def main : IO Unit := do
  IO.println "series,bytes,base,cap,max_offset,accepted,deliveries,final,partitions"
  for (label,xs) in inputs do
    for (base,cap,limit) in [(5,full,full),(0,0,full),(128,16,full),(5,full,8),(64,full,63)] do
      let answer := spec cap base limit xs
      let packets := xs.map (fun b => [b])
      unless pump cap base limit packets == answer do throw <| IO.userError "single"
      for i in [0:xs.length+1] do
        let parts := [[],xs.take i,[],xs.drop i,[]]
        unless pump cap base limit parts == answer do throw <| IO.userError "offset"
      let count := (answer.map fun p => p.2.length).getD 0
      let endPos := (answer.map Prod.fst).getD 0
      IO.println s!"{label},{xs.length},{base},{cap},{limit},{answer.isSome},{count},{endPos},{xs.length+2}"
