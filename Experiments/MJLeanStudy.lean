import RCompress.Formats.Brotli.Snapshots.SmallWeight
import RCompress.Formats.Brotli.Snapshots.PrefixWork

namespace Experiments.MJLeanStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Ordinal

def run : IO Unit := do
  let t := Ordinal.get (Ordinal.compile 31)
  IO.println "length,state,masks,rankReads,unrankReads,baselineReads,lastSavings"
  for n in [:11] do
    for i in [:12] do
      let q := Snapshots.state i
      let ps := language n q
      let mut a := 0
      let mut b := 0
      for (p,k) in ps.zipIdx do
        let xs := witness n q p
        let direct := costs n q xs
        let run := Ordinal.traverse t n q k
        unless run.1 == some p && run.2 == direct.2 && direct.1 ≤ direct.2 &&
            direct.2 ≤ direct.1+n do throw <| IO.userError "work"
        a := a+direct.1
        b := b+direct.2
      IO.println s!"{n},{i},{ps.length},{a},{b},{a+n*ps.length},{a+n*ps.length-b}"

end Experiments.MJLeanStudy
