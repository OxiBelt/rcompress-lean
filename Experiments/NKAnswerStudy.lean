import RCompress.Formats.Container.Store
import RCompress.Formats.Container.Profiles.ProfileAnswers

namespace Experiments.NKAnswerStudy

open RCompress RCompress.Container RCompress.Container.Profiles

def run : IO Unit := do
  IO.println "resources,files,answers,compact,extended,strictExtended"
  for n in [0,1,2,3,7,16] do
    let items := List.replicate n (Store.piece [41,42])
    let mut count := 0
    let mut compact := 0
    let mut extended := 0
    let mut physical := 0
    for c in [Convention.main,.ordering] do
      let config := Profile.mk c false
      for layout in [items,items++[.footer ⟨0,0⟩],Builder.complete items,
          items++[.footer ⟨0,0⟩,.padding 0],Builder.complete items ++ [.padding 0]] do
        for bit in [false,true] do
          let xs := Frame.put (config.convention.encode bit) layout
          let some f := Frame.parse xs | throw <| IO.userError "wire"
          let result := scores f
          for mode in [Convention.main,.ordering] do
            for allow in [false,true] do
              let profile := Profile.mk mode allow
              unless result.read profile == (Container.inspect profile xs).isSome do
                throw <| IO.userError "layout decision"
          count := count+1
          if result.small then compact := compact+1
          if result.large then extended := extended+1
          if result.large && !result.lastPad then physical := physical+1
    IO.println s!"{n},{count},{count*4},{compact},{extended},{physical}"

end Experiments.NKAnswerStudy
