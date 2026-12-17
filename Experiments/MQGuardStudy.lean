import RCompress.Formats.Brotli.Snapshots.Order.PeriodGate

namespace Experiments.MQGuardStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

def run : IO Unit := do
  IO.println "labels,rows,unit,lower,actual,boundaries,outside,rejected,tried,missedPrunes"
  for n in [1,2,3,5,7] do
    for len in [0,1,16,17,65,97] do
      let xs := (List.range len).map fun i => (i/7+i%3)%n
      for u in [0,1,2,3,4,8,13] do
        let f := family u xs
        let low := if u == 0 then 0 else Prune.estimate n u f
        let actual := if u == 0 then Page.charge xs else (assess defaultPolicy n u f).row.bytes
        let prices := [0,low-1,low,low+1,actual-1,actual,actual+1].eraseDups
        let mut out := 0
        let mut rej := 0
        let mut tried := 0
        let mut missed := 0
        for p in prices do
          let evt := Prune.check independent defaultPolicy n xs u p
          match evt with
          | .outside =>
            unless u == 0 || len ≤ 8*u do throw <| IO.userError "outside"
            out := out+1
          | .rejected =>
            unless p ≤ low && p ≤ actual do throw <| IO.userError "unsound"
            rej := rej+1
          | .tried a =>
            unless p > low && a.row.bytes == actual do throw <| IO.userError "unexamined"
            tried := tried+1
            if p ≤ actual then missed := missed+1
        IO.println s!"{n},{len},{u},{low},{actual},{prices.length},{out},{rej},{tried},{missed}"

end Experiments.MQGuardStudy
