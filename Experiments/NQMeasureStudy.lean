import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.AdmissionTrade

namespace Experiments.NQMeasureStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan RCompress.LZ.Reservation.Marks
open RCompress.LZ.Reservation.Marks.Capped

def run : IO Unit := do
  IO.println "policy,limit,h,p,r,maxWords,maxReads,conservative,admitted,solvable,probes,spentWords,spentBits,rows"
  for v in [0,1,32,257,1024,2048,32768] do
    for (h,b,r) in [(1,2,27),(1,2,v+1),(2,3,3),(2,3,4),(3,4,4),(8,10,10)] do
      if h == 1 && v > 2048 && r > 27 then continue
      let p := fixed h b r
      let ref := buildPacked p v
      let u := observed ref
      let cap := 2*priceLimit p v
      let sz := Marks.space p v
      let yes := match ref with | .ok _ => true | .error _ => false
      for (k,words,reads) in [("exact",sz,cap),("oneWordLess",sz-1,cap),
          ("oneBitLess",sz,cap-1),("small",128,4096),("medium",1024,131072)] do
        let q : Resources := ⟨words,reads⟩
        let old := useMarks p v words reads
        let (allow,tests,charged,rows) := match attempt p q v with
          | .ok (.ok m) => (true,m.probes,observed (.ok m),m.size)
          | .ok (.error f) => (true,f.stop.probes,observed (.error f),f.stop.atSize)
          | .error e => (false,e.probes,e.used,e.rows)
        unless decide (Allows q charged) && allow == decide (Allows q u) && (!old || allow) do
          throw <| IO.userError "bound"
        IO.println s!"{k},{v},{h},{b},{r},{words},{reads},{old},{allow},{yes},{tests},{charged.words},{charged.reads},{rows}"

end Experiments.NQMeasureStudy
