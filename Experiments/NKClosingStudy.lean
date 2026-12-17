import RCompress.Formats.Container.Profiles.ShiftedClosing

namespace Experiments.NKClosingStudy

open RCompress RCompress.Container RCompress.Container.Profiles

def run : IO Unit := do
  IO.println "resources,padding,cases,accepted,rejected,placedUnchanged"
  let data : Bytes := [3,2,0,0]
  let ender : Bytes := [3,10,0,0]
  for n in [0,1,2,3,8,16] do
    for trailing in [0,1,2,7] do
      let mut ok := 0
      let mut bad := 0
      for c in [Convention.main,.ordering] do
        for pad in [false,true] do
          let p := Profile.mk c pad
          for flag in [0,1,2,3,4,5,8,12,252,255] do
            for foot in [false,true] do
              let tail := (List.replicate n data).flatten ++ (if foot then ender else []) ++
                List.replicate trailing 0
              let raw := Frame.signature ++ flag.toUInt8::tail
              let first := Container.inspect p raw
              let second := Container.inspect (reverseProfile p) (Profiles.convert raw)
              unless first.map Profiles.change == second do throw <| IO.userError "profile"
              if let some f := first then
                let some g := second | throw <| IO.userError "disagreement"
                unless f.entries == g.entries && f.size == g.size do
                  throw <| IO.userError "offset"
                ok := ok+1
              else bad := bad+1
      IO.println s!"{n},{trailing},{ok+bad},{ok},{bad},{ok}"

end Experiments.NKClosingStudy
