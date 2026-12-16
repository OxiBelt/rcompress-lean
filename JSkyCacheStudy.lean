import RCompress.Formats.Deflate.Learned.SkylineCache

open RCompress Deflate Deflate.Learned Deflate.Learned.Skyline
open RCompress.Deflate.Learned.Skyline.Schedule

def main : IO Unit := do
  IO.println "book,width,method,batch,offers,reads,changes,skipped"
  let ds := (List.range' 1 116).reverse ++ [3,0,1,32769,1,3,8,4097,64,1,32768,1]
  for (b,id) in [Learned.dense,Extreme.model].zipIdx do
    for w in [1,4,16,32,8194,16385] do
      for (m,k) in [Schedule.Method.scalar,.tree].zipIdx do
        for batch in [1,2,4,8,16,32] do
          let mut q := Cache.initial w
          let mut plain := Bank.empty w
          for i in [:128/batch] do
            let step := (ds.drop (batch*i)).take batch
            q := Cache.read b.books w m (Cache.group b.books w q step)
            plain := step.foldl (Bank.write b.books w) plain
            unless q.bank == plain && q.reads ≤ q.changes && q.changes ≤ (i+1)*batch &&
                q.saved == some (readout b.books w plain m) do throw <| IO.userError "refresh"
          IO.println s!"{id},{w},{k},{batch},128,{q.reads},{q.changes},{128/batch-q.reads}"
