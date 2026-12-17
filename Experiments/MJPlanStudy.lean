import RCompress.Formats.Brotli.Snapshots.WeightTable

namespace Experiments.MJPlanStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Ordinal

def run : IO Unit := do
  IO.println "height,stored,weights,queries,rootMax"
  for k in [0,1,2,3,4,5,15,24,31,32,63,128] do
    let a := Ordinal.build k
    let t := Ordinal.values a
    let mut cases := 0
    for n in [:k] do
      let row := Snapshots.counts n
      for j in [:12] do
        let q := Snapshots.state j
        unless t n q == Snapshots.read row q do throw <| IO.userError "entry"
    for n in [0,k/2,k-1,k] do
      for seed in [:48] do
        let xs := (List.range n).map (fun j => UInt8.ofNat (seed*47+j*j*131+13))
        for j in [:12] do
          let q := Snapshots.state j
          let id := rank t q xs
          unless unrank t n q id == some (Snapshots.observe q xs) do
            throw <| IO.userError "board"
          cases := cases+1
    IO.println s!"{k},{a.size},{12*a.size},{cases},{Snapshots.total k}"

end Experiments.MJPlanStudy
