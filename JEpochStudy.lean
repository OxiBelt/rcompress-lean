import RCompress.Formats.Deflate.Learned.LearnedPriceDip
import RCompress.Formats.Deflate.Learned.SkylineRefresh

open RCompress LZ Deflate Deflate.Learned Deflate.Learned.Skyline

def main : IO Unit := do
  let models := [Learned.dense,Extreme.model,Skyline.FarChoice.studyBook,trained []]
  IO.println "book,width,spans,top,changes,reads,tokens"
  for (b,id) in models.zipIdx do
    for w in [1,4,8,16,32] do
      for n in [3,8,16,32,64] do
        let v := List.replicate n (0 : UInt8)
        let r : Learned.Request := ⟨v,v,1,24,w,64⟩
        let spans := JointFixed.Sweep.spans r n
        let top := JointFixed.Sweep.top r n
        let q := JointFixed.Calendar.build top spans
        let fast := Skyline.Schedule.lazyRun b.books w top q .tree (top-2)
        let old := Skyline.Schedule.run b.books w top q .scalar (top-2)
        unless fast.store.bank == old.bank && fast.tokens == old.tokens &&
            fast.store.reads ≤ fast.store.changes && fast.store.changes ≤ spans.length do
          throw <| IO.userError "stored"
        IO.println s!"{id},{w},{spans.length},{top},{fast.store.changes},{fast.store.reads},{fast.tokens.length}"
