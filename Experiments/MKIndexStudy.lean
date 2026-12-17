import RCompress.Formats.Brotli.Snapshots.LayoutPrices
import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Snapshots.ReadOnlyRows

namespace Experiments.MKIndexStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Palette

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w := s.dict.words
  IO.println "source,policy,cap,rows,payload,probes,covered"
  let choices : List (Nat → Palette.Form) := [fun _ => .raw,fun _ => .ranked,
    fun _ => .direct,fun _ => .compact,fun i => Palette.forms[i%4]?.getD .raw]
  for (src,j) in [w,{w with data := w.data.extract 0 33}].zipIdx do
    for (choose,t) in choices.zipIdx do
      for cap in [0,1,16,512] do
        let f := builder .compact 16 choose
        let a := Palette.indexed f src cap
        let mut probes := 0
        let mut seen := 0
        for n in [:34] do
          let rows := population src.depths n
          for i in [0,1,15,16,cap-1,cap,rows-1,rows] do
            let xs := src.fetch n i
            let expected := if 4 ≤ n && n ≤ 31 && i < min cap rows then
                some (Palette.image xs) else none
            unless Palette.resolve a n i xs.length == expected do throw <| IO.userError "query"
            if expected.isSome then seen := seen+1
            probes := probes+1
        let bytes := a.foldl (fun v p => v+p.payload) 0
        IO.println s!"{j},{t},{cap},{a.size},{bytes},{probes},{seen}"

end Experiments.MKIndexStudy
