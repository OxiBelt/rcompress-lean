import RCompress.Algorithms.Checkpoint.ComparableSnapshots

namespace Experiments.NFChoiceStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint

def run : IO Unit := do
  IO.println "window,source,traces,reaches,agreements,differentHistory"
  for w in [1,2,4,8,32,64,256] do
    for n in [1,3,w/2+1,w,w+5] do
      let a := (List.range n).toArray.map (fun i => (i*83+1).toUInt8)
      let p := Limits.mk w 1 258
      let d := min n w
      let choices := [[],[Token.lit 99],[Token.copy d 1],[Token.copy d 16],
        [Token.copy 1 31],[Token.lit 47,Token.copy d 3],[Token.copy d 4,Token.copy d 4]]
      let reaches := [0,1,w/2,w-1,w]
      let mut ok := 0
      let mut distinct := 0
      for r in reaches do
        for ts in choices do
          let original := observe p r a.toList ts
          for mode in methods do
            let g := recoverWith w r a ts mode
            unless original.isSome && original == observe p r g ts do
              throw <| IO.userError "comparison scope"
            if retain w a.toList != g then distinct := distinct+1
            ok := ok+1
      IO.println s!"{w},{n},{choices.length},{reaches.length},{ok},{distinct}"

end Experiments.NFChoiceStudy
