import RCompress.Formats.Shared.Compile
import RCompress.Formats.Shared.Search.Share.ProjectClasses

namespace Experiments.LYGroupStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Share

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "builtins"
  let custom := fun n => (List.range 255).toArray.map fun i =>
    Transform.mk [UInt8.ofNat (i%n)] (if i%2 == 0 then .first (.shift i) else .all (.shift i)) []
  IO.println "bank,ranks,classes,families,largestGroup,shared"
  for (ts,k) in ([s.transforms] ++ [1,2,3,7,32,63,127,254,255].map custom).zipIdx do
    let js := jobs ts
    let fs := families js
    let groups := fs.map (members js)
    let n := (groups.map List.length).max?.getD 0
    unless groups.flatten.length == js.length && groups.all (fun g => !g.isEmpty) &&
        rowCount groups.flatten == ts.size do throw <| IO.userError "classes"
    IO.println s!"{k},{ts.size},{js.length},{fs.length},{n},{js.length-fs.length}"

end Experiments.LYGroupStudy
