import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.MarkEffort

namespace Experiments.NPTimeStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan RCompress.LZ.Reservation.Marks

def run : IO Unit := do
  IO.println "limit,h,p,r,completed,writePrice,probeTests,forward,reconstruct,totalBits,priceBound,success"
  for v in [0,1,2,3,4,7,12,15,32,64,128,512,2048,8192,32768] do
    for (h,b,r) in [(1,2,v+1),(1,2,31),(2,3,3),(2,3,4),(3,4,4),(4,6,4),(9,10,11)] do
      if v > 2048 && h == 1 && r > 31 then continue
      let q := fixed h b r
      let (n,price,probes,pre,post,yes) := match buildPacked q v with
        | .ok m => (m.size-1,m.high,m.probes,m.reads,(Marks.replay m).2,true)
        | .error x => (x.stop.atSize-1,x.reads,x.stop.probes,x.reads,0,false)
      let cap := priceLimit q v
      if yes then
        unless pre+v == price && post == price && pre+post == 2*price-v &&
            pre+post+probes ≤ 2*cap+v do throw <| IO.userError "success work"
      else unless probes+pre ≤ 2*v-1+cap do throw <| IO.userError "failed work"
      IO.println s!"{v},{h},{b},{r},{n},{price},{probes},{pre},{post},{pre+post},{cap},{yes}"

end Experiments.NPTimeStudy
