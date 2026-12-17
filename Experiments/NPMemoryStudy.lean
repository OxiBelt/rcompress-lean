import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.MarkFootprint

namespace Experiments.NPMemoryStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan RCompress.LZ.Reservation.Marks

def run : IO Unit := do
  IO.println "limit,h,p,r,completed,rows,price,words,maxWords,wordBytes,padding,hit"
  for v in [0,1,31,32,33,63,64,65,127,256,1024,2048,32768,131072] do
    for (h,b,r) in [(1,2,13),(1,2,v+1),(2,3,3),(2,3,4),(3,4,4),(4,6,5),(8,10,10)] do
      if h == 1 && v > 2048 && r > 13 then continue
      let p := fixed h b r
      let (done,sz,cost,count,hit) := match buildPacked p v with
        | .ok m => (m.size-1,m.size,m.high,m.bits.size,true)
        | .error e => (e.stop.atSize-1,e.stop.atSize,e.reads,e.words,false)
      let upper := space p v
      unless count == cost/64+1 && cost < 64*count && 64*count ≤ cost+64 && count ≤ upper do
        throw <| IO.userError "footprint"
      IO.println s!"{v},{h},{b},{r},{done},{sz},{cost},{count},{upper},{count*8},{count*64-cost-1},{hit}"

end Experiments.NPMemoryStudy
