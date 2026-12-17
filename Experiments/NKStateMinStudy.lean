import RCompress.Formats.Container.Profiles.FlagStateMinimum

namespace Experiments.NKStateMinStudy

open RCompress RCompress.Container RCompress.Container.Profiles

def run : IO Unit := do
  IO.println "alreadySeen,state,continuations,separatedPairs,distinctReplies"
  let suffix := List.replicate 5 (0 : UInt8)
  let paths := (List.range 6).map (fun i => List.replicate i (0 : UInt8))
  let answers := paths.map (fun x => (Profiles.convert (x++suffix)).drop x.length)
  unless answers.eraseDups.length == 6 do throw <| IO.userError "states"
  for n in [0:11] do
    let x := List.replicate n (65 : UInt8)
    let mut tested := 0
    let mut separated := 0
    for y in paths do
      let z := (Profiles.convert (x++y)).drop n
      unless z == (edit (5-n) y).1 do throw <| IO.userError "resume"
      tested := tested+1
      if (Profiles.convert (x++suffix)).drop n != (Profiles.convert (y++suffix)).drop y.length then
        separated := separated+1
    IO.println s!"{n},{5-n},{tested},{separated},{answers.eraseDups.length}"

end Experiments.NKStateMinStudy
