import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Shared.Masks.ActiveTable

namespace Experiments.MHFlagsStudy

open RCompress RCompress.Shared RCompress.Shared.Masks
open RCompress.Brotli Brotli.Segment Brotli.Segment.Tile

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  IO.println "transforms,bindings,stride,touched,activeGroups,enabled"
  for t in [0,1,8,63,64] do
    let groups := ((List.range t).map fun i =>
      let op := if i%3 == 0 then Action.all .ferment else Action.first (.shift i)
      Array.replicate (i+1) (Transform.mk [] op [])).toArray
    let l : Masks.Library := ⟨s,#[],groups⟩
    for n in [0,1,8,64] do
      for stride in [0,1,7,113] do
        let bs := (List.range n).map fun i => Binding.mk 0 (UInt8.ofNat (i*stride))
        let seen := (bs.map l.index).eraseDups
        let status := Masks.flags l bs
        let policy : Policy := fun i _ => i+1
        let a := indexed policy l bs
        unless status.size == l.arity && a == filtered policy l bs do
          throw <| IO.userError "projection"
        for i in [:l.arity] do
          let want := seen.contains i && (l.group i).any fullWord
          unless status[i]? == some want do throw <| IO.userError "table"
        let on := (status.filter id).size
        IO.println s!"{t},{n},{stride},{seen.length},{on},{(a.filter (fun x => x.limit > 0)).length}"

end Experiments.MHFlagsStudy
