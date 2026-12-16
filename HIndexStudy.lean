import RCompress.Algorithms.Waves.PreferenceTicket

open RCompress.LZ.Wave Preference.Demo

def main : IO Unit := do
  IO.println "n,groups,inputs,distinct,retained,first_source,last_source"
  for n in [1,2,3,5,16,65,130] do
    for groups in [1,3,17] do
      let base := sample n groups 29
      let xs := base ++ base
      let ys := order.tagged.prune xs.zipIdx
      let positions := ys.map Prod.snd
      unless ys.map Prod.fst == order.prune xs &&
          positions.all (fun i => n ≤ i && i < 2*n) do throw <| IO.userError "duplicate"
      IO.println s!"{n},{groups},{xs.length},{xs.eraseDups.length},{ys.length},{positions.headD 0},{positions.getLast?.getD 0}"
