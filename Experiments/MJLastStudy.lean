import RCompress.Formats.Brotli.Snapshots.CountGrid
import RCompress.Formats.Brotli.Snapshots.ImplicitLast

namespace Experiments.MJLastStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Ordinal

def run : IO Unit := do
  IO.println "branches,profiles,queries,rawDifferent,checkedDifferent,originalReads,implicitReads"
  for n in [:6] do
    let rs := (List.range n).map Snapshots.state
    let mut tests := 0
    let mut changed := 0
    let mut direct := 0
    let mut compressed := 0
    for k in [:4^n] do
      let w := fun q => k/4^(Snapshots.slot q)%4
      let check := fun z : Snapshots.State × Nat =>
        if z.2 < w z.1 then some z else none
      for i in [:Ordinal.size w rs+3] do
        let got := Ordinal.defer w rs i
        let want := Ordinal.locate w rs i
        let a := inspections w rs i
        unless got.1.bind check == want && got.2 == min a (n-1) do
          throw <| IO.userError "deferred"
        if got.1 != want then changed := changed+1
        tests := tests+1
        direct := direct+a
        compressed := compressed+got.2
    IO.println s!"{n},{4^n},{tests},{changed},0,{direct},{compressed}"

end Experiments.MJLastStudy
