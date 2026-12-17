import RCompress.Formats.Shared.Search.AttainSearch
import RCompress.Formats.Brotli.Snapshots.WordResolution

namespace Experiments.MKSourceStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Palette

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let d := s.dict
  let t := Shared.Search.Length.Saturated.dict s
  let empty : Dictionary := {t with transforms := #[]}
  IO.println "cap,shift,bindings,metadata,lookups,successful"
  for cap in [0,1,8,128] do
    for shift in [:4] do
      let ps := [t,d,empty,d,t].zipIdx.map fun (a,i) =>
        let choose := fun n => Palette.forms[(n+i+shift)%4]?.getD .raw
        Palette.make (Palette.builder .flat 8 choose) cap a
      let mut count := 0
      let mut hits := 0
      for n in [0,3,4,6,12,23,24,25,31,32] do
        let mut low := 0
        for x in ps do
          let stop := x.dict.capacity n
          for i in [low-1,low,low+cap-1,low+cap,low+stop/2,low+stop-1,low+stop] do
            let a := Palette.search n ps i
            unless a == Brotli.lookup n [t,d,empty,d,t] i do throw <| IO.userError "order"
            if a.isSome then hits := hits+1
            count := count+1
          low := low+stop
      let used := (ps.map fun p => p.rows.foldl (fun v r => v+r.payload) 0).sum
      IO.println s!"{cap},{shift},{ps.length},{used},{count},{hits}"

end Experiments.MKSourceStudy
