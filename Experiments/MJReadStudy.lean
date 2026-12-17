import RCompress.Formats.Brotli.Snapshots.MaskUnrank

namespace Experiments.MJReadStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Ordinal

def run : IO Unit := do
  let a := ((List.range 12).map Snapshots.counts).toArray
  let t : Table := fun n => Snapshots.read (a[n]?.getD #[])
  IO.println "length,state,valid,invalid,witnessRanks"
  for n in [:12] do
    for i in [:12] do
      let q := Snapshots.state i
      let oracle := (language n q).toArray
      let mut checked := 0
      for (p,k) in oracle.zipIdx do
        unless unrank t n q k == some p do throw <| IO.userError "unrank"
        if k%37 == 0 then
          unless rank t q (witness n q p) == k do throw <| IO.userError "rerank"
          checked := checked+1
      for k in [oracle.size,oracle.size+1,2^64-1] do
        unless (unrank t n q k).isNone do throw <| IO.userError "padding rank"
      IO.println s!"{n},{i},{oracle.size},3,{checked}"

end Experiments.MJReadStudy
