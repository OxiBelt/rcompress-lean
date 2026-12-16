import RCompress.Formats.Zstd.Templates.Schedule.Robust.NestedLoss
import RCompress.Formats.Zstd.Templates.Schedule.Robust.CappedLedger

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "input,incoming,cap,minimum,charge,risk,marks,extra"
  let options := [[costly],[Nested.both],[Nested.both,Nested.right],[spike 240],
    [costly,spike 0],Nested.source]
  for (xs,i) in options.zipIdx do
    let js := jobs xs
    for s in ([none,some 0,some 238,some 239] : List State) do
      let base := value s js
      for b in [0,1,3,5,6,8,14] do
        let q := withLimit s js b
        let best := decideBatch s js
        unless q.cost ≤ base+min b 6 && q.risk ≤ 14 &&
            (b < 6 || q == best) && q.cost == (Group.body (render s q.marks xs.length xs)).length do
          throw <| IO.userError "bound"
        IO.println s!"{i},{(s.map Fin.val).getD 241},{b},{base},{q.cost},{q.risk},{q.marks.length},{q.cost-base}"
