import RCompress.Formats.Zstd.Catalogue.RegistryFrame

namespace Experiments.NHFrameStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue

def run : IO Unit := do
  IO.println "window,request,cases,accepted,missing,limited"
  let c := Contract.mk httpMax .inclusive .localUse (fun _ => none)
  let es : List Entry := [⟨0,.raw 0 (List.replicate 9 1)⟩,⟨13,.raw 13 (List.replicate 8 2)⟩]
  let .ok s := provision c es | throw <| IO.userError "setup"
  for w in [131072,httpMax,httpMax+1] do
    for id in [0,1,13,32768,2^31,2^32-1] do
      let mut accepted := 0
      let mut missing := 0
      let mut limited := 0
      for xs in [[],[1],[2,2,2],[4,5,6],List.replicate 100 65] do
        let h := Header.mk w id (some xs.length) false
        let f := Frame.standard h [selectBlock true xs] none
        for k in [0,1,2,3,99,100] do
          let result := decodeFrame s.settings k f
          let listed := id == 0 || id == 13
          unless result == (if w ≤ httpMax && listed && xs.length ≤ k then some xs else none) do
            throw <| IO.userError "registry frame"
          if result.isSome then accepted := accepted+1
          else if !listed && w ≤ httpMax then missing := missing+1
          else limited := limited+1
      IO.println s!"{w},{id},{accepted+missing+limited},{accepted},{missing},{limited}"

end Experiments.NHFrameStudy
