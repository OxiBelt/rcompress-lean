import RCompress.Formats.Brotli.Snapshots.SmallWeight
import RCompress.Formats.Brotli.Snapshots.ClosedInverse

namespace Experiments.MJUpperStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Ordinal

open RCompress.Brotli.Snapshots.Ordinal.Peak

def run : IO Unit := do
  IO.println "length,root,largest,achieved,closedChecks,rejections"
  let t := Ordinal.get (Ordinal.compile 31)
  for n in [:129] do
    let line := rows .decoder n
    let mut checked := 0
    let mut bad := 0
    let mut found := 0
    let fresh := Snapshots.read line (0,0)
    unless fresh == 2*(n-1) do throw <| IO.userError "initial"
    for i in [:12] do
      let q := Snapshots.state i
      let limit := Snapshots.read line q
      if n ≥ 4 then
        unless limit+q.1+q.2+2 == 2*n do throw <| IO.userError "closed"
        checked := checked+1
      if n ≤ 31 then
        let xs := Peak.worst .decoder n q
        let ans := Ordinal.traverse t n q (rank t q xs)
        unless ans.2 == limit && ans.1.isSome do throw <| IO.userError "extreme"
        found := found+1
        let reject := Ordinal.traverse t n q (2^64-1)
        unless reject.1.isNone && reject.2 ≤ limit do throw <| IO.userError "invalid"
        bad := bad+1
    IO.println s!"{n},{fresh},{line.foldl max 0},{found},{checked},{bad}"

end Experiments.MJUpperStudy
