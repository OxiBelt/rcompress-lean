import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.MarkComparison

namespace Experiments.NPFrontStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan RCompress.LZ.Reservation.Marks

def run : IO Unit := do
  IO.println "policy,limit,h,p,r,maxWords,maxReads,costBound,wordBound,selected,actualFits,feasible"
  for v in [0,1,32,257,1024,2048,32768] do
    for (h,b,r) in [(1,2,27),(1,2,v+1),(2,3,3),(2,3,4),(3,4,4),(8,10,10)] do
      if h == 1 && v > 2048 && r > 27 then continue
      let p := fixed h b r
      let cap := 2*priceLimit p v
      let sz := Marks.space p v
      let base := Plan.solve p v
      let (w,q) := match buildPacked p v with
        | .ok m => (m.bits.size,m.reads+(Marks.replay m).2)
        | .error e => (e.words,e.reads)
      for (k,words,reads) in [("exact",sz,cap),("oneWordLess",sz-1,cap),
          ("oneBitLess",sz,cap-1),("small",128,4096),("medium",1024,131072)] do
        let chosen := useMarks p v words reads
        let fits := decide (w ≤ words ∧ q ≤ reads)
        unless (!chosen || fits) && Marks.select p v words reads == base do
          throw <| IO.userError "threshold"
        IO.println s!"{k},{v},{h},{b},{r},{words},{reads},{cap},{sz},{chosen},{fits},{base.isSome}"

end Experiments.NPFrontStudy
