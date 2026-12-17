import RCompress.Algorithms.Reservation.SafeMinimax

namespace Experiments.NTDirectStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels

def run : IO Unit := do
  IO.println "v,d,h,peak,r,events,regret,terminal,checkedTable"
  for v in [0,1,2,7,13,31,127,511,2048,32768,2^23,2^24-16,2^62-16] do
    for (d,h,b,r) in [(1,2,3,4),(1,3,3,4),(2,3,5,9),(8,9,17,81),(1,8,10,10)] do
      if pos : 0 < d then
        if room : d ≤ Inverse.factor h b d then
          let p := ratio h b r d pos
          let s := Levels.rational h b d pos room
          let xs := Levels.emit s v
          let score := v-xs.length
          unless xs == Levels.policy s v && xs.length == (Inverse.path h b d v).length &&
              greedy p v == some xs && accepts p xs do throw <| IO.userError "direct"
          let checked := decide (v ≤ 32768)
          if checked then
            unless Regret.solve p v == some xs do throw <| IO.userError "search"
          IO.println s!"{v},{d},{h},{b},{r},{xs.length},{score},{xs.sum},{checked}"

end Experiments.NTDirectStudy
