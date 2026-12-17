import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.FrontierBound

namespace Experiments.NQBoundStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan RCompress.LZ.Reservation.Marks
open RCompress.LZ.Reservation.Marks.Capped

def run : IO Unit := do
  IO.println "target,h,p,r,rows,inPlace,newWords,zeroWords,maxBudgetJump,finalBits"
  for v in [1,2,31,32,63,64,127,511,2048] do
    for (h,b,r) in [(1,2,v+1),(1,2,16),(2,3,3),(2,3,4),(3,4,4),(7,9,8)] do
      let p := fixed h b r
      let mut m := seedState
      let mut same := 0
      let mut grown := 0
      let mut gaps := 0
      let mut high := 0
      for _ in [0:v] do
        let (a,q) := Marks.inspect p m
        unless q ≤ m.high && a.probes ≤ 2*m.size-1 do throw <| IO.userError "scan"
        if a.index ≥ m.size then
          unless q == m.high do throw <| IO.userError "stop"
          break
        let u := nextUse m a
        let prior := installed m
        let add := u.words-prior.words
        if add == 0 then same := same+1
        grown := grown+add
        gaps := gaps+(add-1)
        high := max high (u.reads-prior.reads)
        m := Marks.update m a q
        unless installed m == u && decide (Allows u prior) do throw <| IO.userError "new row"
      IO.println s!"{v},{h},{b},{r},{m.size},{same},{grown},{gaps},{high},{m.high}"

end Experiments.NQBoundStudy
