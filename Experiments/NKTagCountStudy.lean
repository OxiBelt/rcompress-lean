import RCompress.Formats.Container.Profiles.ProfileMaskMinimum

namespace Experiments.NKTagCountStudy

open RCompress RCompress.Container RCompress.Container.Profiles

def run : IO Unit := do
  IO.println "class,bytes,wire,mainStrict,mainPadding,orderingStrict,orderingPadding"
  for i in List.finRange 5 do
    let xs := sample i
    let q := Profiles.classify xs
    let terms := profiles.map (indicator xs)
    let answers := profiles.map fun p => q.allows p
    unless terms == answers && Profiles.rank q == i.val do throw <| IO.userError "mask"
    let wire := String.intercalate "-" (xs.map toString)
    let flags := String.intercalate "," (terms.map toString)
    IO.println s!"{i.val},{xs.length},{wire},{flags}"

end Experiments.NKTagCountStudy
