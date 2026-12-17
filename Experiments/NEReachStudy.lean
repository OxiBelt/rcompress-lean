import RCompress.Algorithms.Seeds.BorrowedGuard

namespace Experiments.NEReachStudy

open RCompress RCompress.LZ RCompress.LZ.Seed

def run : IO Unit := do
  IO.println "window,probes,legal,falseRejectionsByCapacity,falseAcceptancesByAvailability"
  for w in [0,1,2,3,7,8,16,32,64] do
    let mut legal := 0
    let mut all := 0
    let mut short := 0
    let mut long := 0
    for n in [0:w+3] do
      let a := (List.range n).toArray.map (fun i => (5*i+1).toUInt8)
      for k in [0,1,2,5,9,17,65] do
        let x := (List.range k).map (fun i => (73*i+7).toUInt8)
        let small := (compact w a).append x
        let full := (direct w a).append x
        for d in [1:w+k+3] do
          all := all+1
          if d ≤ w && d ≤ small.available then
            legal := legal+1
            if small.base.cells.size < d then short := short+1
            unless d ≤ full.available && full.back d == small.back d &&
              small.back d == (a.toList ++ x)[n+k-d]?.getD 0 do
              throw <| IO.userError "compact address"
          else
            if d ≤ small.available then long := long+1
            if d ≤ w && d ≤ full.available then throw <| IO.userError "compact false negative"
    IO.println s!"{w},{all},{legal},{short},{long}"

end Experiments.NEReachStudy
