import RCompress.Formats.Deflate.Learned.LearnedPriceDip
import RCompress.Formats.Deflate.Learned.SkylineUpdates

open RCompress Deflate Deflate.Learned Deflate.Learned.Skyline

def main : IO Unit := do
  IO.println "book,width,offers,changed,repeat_changes"
  let data := (List.range' 1 96).reverse ++ [0,32769]
  for (b,id) in [Learned.dense,Extreme.model,Skyline.FarChoice.studyBook].zipIdx do
    for w in [1,2,4,8,16,32,64,256,1024,16385] do
      let mut table := Bank.empty w
      let mut changes := 0
      let mut repeated := 0
      for d in data do
        let next := Bank.write b.books w table d
        let seen := Bank.changed b.books w d table
        unless seen == (table != next) do throw <| IO.userError "touch"
        if seen then changes := changes+1
        table := next
      for d in data do
        if Bank.changed b.books w d table then repeated := repeated+1
        table := Bank.write b.books w table d
      unless repeated == 0 do throw <| IO.userError "stability"
      IO.println s!"{id},{w},{data.length},{changes},{repeated}"
