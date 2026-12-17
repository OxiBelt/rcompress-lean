import RCompress.Formats.Container.Store
import RCompress.Formats.Container.Profiles.FinalBit

namespace Experiments.NKFootStudy

open RCompress RCompress.Container RCompress.Container.Profiles

def run : IO Unit := do
  IO.println "leading,trailing,bytes,strict,tolerant,footStrict,footTolerant"
  let data := Store.piece []
  for lead in [0,1,2,3,4,7,17] do
    for trailing in [0,1,2,3,4,7,17] do
      let pieces := [data] ++ List.replicate lead (.padding 0) ++ [.footer ⟨0,0⟩] ++
        List.replicate trailing (.padding 0)
      let xs := Frame.put 4 pieces
      let some f := Frame.parse xs | throw <| IO.userError "grammar"
      let z := f.entries.foldl Watch.push Watch.start
      let a := (Container.inspect strict xs).isSome
      let b := (Container.inspect relaxed xs).isSome
      let u := (z.view strict).foot.permits xs.length 0
      let v := (z.view relaxed).foot.permits xs.length 0
      unless a == u && b == v && b && a == (trailing == 0) && xs.length == 13+lead+trailing do
        throw <| IO.userError "padding judgment"
      IO.println s!"{lead},{trailing},{xs.length},{a},{b},{u},{v}"

end Experiments.NKFootStudy
