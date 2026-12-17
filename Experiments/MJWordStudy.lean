import RCompress.Formats.Brotli.Snapshots.StandaloneMinimum
import RCompress.Formats.Brotli.Snapshots.SmallWeight

namespace Experiments.MJWordStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Ordinal

def run : IO Unit := do
  let a := Ordinal.compile 31
  let t := Ordinal.get a
  let b := Ordinal.values (Ordinal.build 31)
  IO.println "bytes,storedRows,tableBytes,queries,maxSampleIndex,initialBits,allArrivalsBits"
  for n in [:32] do
    let mut top := 0
    let mut cases := 0
    for i in [:12] do
      let q := Snapshots.state i
      for seed in [:128] do
        let xs := (List.range n).map fun j => UInt8.ofNat (seed*107+j*(j+79))
        let key := (Ordinal.save a q xs).toNat
        unless key == rank b q xs && unrank t n q key == some (Snapshots.observe q xs) do
          throw <| IO.userError "narrowing"
        top := max top key
        cases := cases+1
      let amount := Snapshots.read (Snapshots.counts n) q
      unless (unrank t n q (amount-1)).isSome && (unrank t n q amount).isNone do
        throw <| IO.userError "edge"
    IO.println s!"{n},{a.size},{a.size*96},{cases},{top},{Snapshots.bits (Snapshots.total n)},{Snapshots.bits ((Snapshots.counts n).foldl max 0)}"

end Experiments.MJWordStudy
