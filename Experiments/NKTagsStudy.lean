import RCompress.Formats.Container.Store
import RCompress.Formats.Container.Profiles.PossibleProfiles

namespace Experiments.NKTagsStudy

open RCompress RCompress.Container RCompress.Container.Profiles

def run : IO Unit := do
  IO.println "version,checked,neither,mainBoth,mainTolerant,orderingBoth,orderingTolerant"
  let item := Store.piece [0,1,2]
  let shapes := [[item],[item,item],[item,.footer ⟨0,0⟩],
    [item,.footer ⟨0,0⟩,.padding 0],[item,.footer ⟨0,0⟩,.footer ⟨0,0⟩],
    Builder.complete [item,item],[.padding 0],[]]
  for v in [0:4] do
    let mut denied := 0
    let mut mainBoth := 0
    let mut mainLate := 0
    let mut inverseBoth := 0
    let mut inverseLate := 0
    for j in [0:64] do
      for parts in shapes do
        let xs := Frame.put (4*j+v).toUInt8 parts
        let result := ((Frame.parse xs).map (fun f => verdict (scores f))).getD .neither
        for c in [Convention.main,.ordering] do
          for pad in [false,true] do
            let p := Profile.mk c pad
            unless result.allows p == (Container.inspect p xs).isSome do
              throw <| IO.userError "class"
        match result with
        | .neither => denied := denied+1
        | .accepts .main false => mainBoth := mainBoth+1
        | .accepts .main true => mainLate := mainLate+1
        | .accepts .ordering false => inverseBoth := inverseBoth+1
        | .accepts .ordering true => inverseLate := inverseLate+1
    IO.println s!"{v},{64*shapes.length},{denied},{mainBoth},{mainLate},{inverseBoth},{inverseLate}"

end Experiments.NKTagsStudy
