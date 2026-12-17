import RCompress.Formats.Container.Store
import RCompress.Formats.Container.Profiles.PaddingWitness

namespace Experiments.NKLastStudy

open RCompress RCompress.Container RCompress.Container.Profiles

def run : IO Unit := do
  IO.println "prior,flag,attempts,matching,validStrict,validRelaxed"
  let states : List Container.Stream.AtEnd := [.absent,.final ⟨0,0⟩,.final ⟨18,9⟩,.invalid]
  let rows := Builder.rows [.padding 0,.padding 5,Store.piece [1,2],
    .directory ⟨0,[]⟩,.footer ⟨0,0⟩,.footer ⟨18,9⟩]
  for i in [0:states.length] do
    let s : Container.Stream.Tail := ⟨states[i]?.getD .invalid,none⟩
    for flag in [false,true] do
      let mut same := 0
      let mut physicalOK := 0
      let mut relaxedOK := 0
      for a in rows do
        let later := Container.Stream.Tail.step relaxed s a
        let other := Container.Stream.Tail.step strict (physical s flag) a
        unless other == physical later a.isPad do throw <| IO.userError "footer step"
        same := same+1
        if other.foot.permits 18 9 then physicalOK := physicalOK+1
        if later.foot.permits 18 9 then relaxedOK := relaxedOK+1
      IO.println s!"{i},{flag},{rows.length},{same},{physicalOK},{relaxedOK}"

end Experiments.NKLastStudy
