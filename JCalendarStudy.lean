import RCompress.Formats.Deflate.Learned.DistanceHistory
import RCompress.Formats.Deflate.Learned.LearnedPriceDip
import RCompress.Formats.Deflate.Learned.SkylineCalendar

open RCompress LZ Deflate Deflate.Learned Deflate.Learned.Skyline

def main : IO Unit := do
  IO.println "book,width,spans,maximum,updates,issued"
  let data : List Bytes := [[],[1,2,3],List.replicate 16 0,
    (List.range 29).map (fun i => UInt8.ofNat (i%3))]
  for (b,id) in [Learned.dense,Extreme.model,Skyline.FarChoice.studyBook].zipIdx do
    for w in [2,4,16,32] do
      for v in data do
        let r : Learned.Request := ⟨v,v,17,32,w,128⟩
        let spans := JointFixed.Sweep.spans r v.length
        let top := JointFixed.Sweep.top r v.length
        let q := JointFixed.Calendar.build top spans
        let xs := Skyline.Schedule.run b.books w top q .scalar (top-2)
        let ys := Skyline.Schedule.run b.books w top q .tree (top-2)
        let updates := JointFixed.Calendar.updates q top (top-2)
        unless xs.tokens == ys.tokens && xs.bank == ys.bank && updates == spans.length &&
            xs.tokens.all b.enabled do throw <| IO.userError "calendar"
        IO.println s!"{id},{w},{spans.length},{top},{updates},{xs.tokens.length}"
