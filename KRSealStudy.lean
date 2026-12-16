import RCompress.Formats.Zstd.Templates.Schedule.Robust.NestedLoss
import RCompress.Formats.Zstd.Templates.Schedule.Robust.CommittedPaths

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "size,initial,final,body,blocks,finalBatch,lastFlags"
  for n in [:9] do
    let xs := (Nested.source ++ [costly,spike 240]).take n
    for s in ([none,some 0,some 238,some 239,some 240] : List State) do
      let q := decideBatch s (jobs xs)
      for finalFlag in [true,false] do
        let bs := segment finalFlag s q.marks n xs
        let t := exitState s q.marks
        let some (out,st) := Templates.loop (Group.ctx .rfc) (tracks s) [] xs.flatten.length bs
          | throw <| IO.userError "decode"
        let e := st.tree.bind Huffman.Pairs.identify
        let m := (bs.filter Block.last).length
        unless out == xs.flatten && e == t && bs.length == n && m == (if n > 0 && finalFlag then 1 else 0)
            && (Group.body bs).length == q.cost do throw <| IO.userError "exit"
        IO.println s!"{n},{(s.map Fin.val).getD 241},{(t.map Fin.val).getD 241},{q.cost},{bs.length},{finalFlag},{m}"
