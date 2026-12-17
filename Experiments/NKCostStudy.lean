import RCompress.Formats.Container.PacketExecution
import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Container.Store
import RCompress.Formats.Container.Profiles.DiagnosisCost

namespace Experiments.NKCostStudy

open RCompress RCompress.Container RCompress.Container.Profiles

def run : IO Unit := do
  IO.println "bitValue,shape,items,grant,mainCalls,orderingCalls,jointCalls,saved,mainExtra"
  let some std := Brotli.standard | throw <| IO.userError "Brotli"
  let item := Store.piece [67]
  let foot := Piece.footer ⟨0,0⟩
  for flag in [0,4] do
    let initial := Profiles.begin flag
    for n in [0,1,2,4,8,16,64,128] do
      let data := List.replicate n item
      for (name,pieces) in [("raw",data),("footer",data++[foot]),
          ("index",Builder.complete data),("late",[item,foot,.padding 0]++data),
          ("dead",[item,foot,foot]++data)] do
        let entries := Builder.rows pieces
        for k in [0,1,2,n/2,n,n+1] do
          let push := Container.Stream.Extraction.step {} std
          let z : Container.Stream.Extraction.State := ({},k)
          let run := fun p => calls (Container.Stream.LayoutState.attempt p) push (initial.read p) z entries
          let m := run relaxed
          let o := run other
          let both := calls continueWith push initial z entries
          unless both == max m o && both ≤ entries.length do throw <| IO.userError "work"
          IO.println s!"{flag},{name},{n},{k},{m},{o},{both},{m+o-both},{both-m}"

end Experiments.NKCostStudy
