import RCompress.Formats.Brotli.Snapshots.SmallWeight
import RCompress.Formats.Brotli.Snapshots.IntervalPaths

namespace Experiments.MJPathStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Ordinal

def simulate (t : Table) : Nat → Snapshots.State → Nat → Bytes
  | 0, _, _ => []
  | n+1, q, i =>
    match (Ordinal.defer (t n) (Snapshots.edges n q) i).1 with
    | none => []
    | some (r,j) => Snapshots.pick n q r :: simulate t n r j

def run : IO Unit := do
  let t := Ordinal.get (Ordinal.compile 31)
  IO.println "length,arrival,queries,valid,failed,sameAsFinal,rootReads"
  for n in [:32] do
    let row := Snapshots.counts n
    for i in [:12] do
      let q := Snapshots.state i
      let cap := Snapshots.read row q
      let finalWord := simulate t n q (cap-1)
      let mut valid := 0
      let mut same := 0
      let values := [0,cap/3,cap/2,cap-1,cap,cap+2,2^64-1,2^80]
      for j in values do
        let xs := simulate t n q j
        let got := Ordinal.traverse t n q j
        unless xs.length == n && (costs n q xs).2 == got.2 do throw <| IO.userError "trace"
        if j < cap then
          unless got.1 == some (Snapshots.observe q xs) do throw <| IO.userError "output"
          valid := valid+1
        else if xs == finalWord then same := same+1
      IO.println s!"{n},{i},{values.length},{valid},{values.length-valid},{same},{(costs n q finalWord).2}"

end Experiments.MJPathStudy
