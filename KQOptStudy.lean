import RCompress.Formats.Zstd.Templates.Schedule.FixedMinimum

open RCompress Zstd.Templates.Schedule
def main : IO Unit := do
  IO.println "origin,blocks,credit,none,incoming,benefit,writes"
  for a in List.finRange 241 do
    for n in [0,1,2,3,4,8] do
      let js := List.replicate n (Job.mk 41 27 [a])
      let f := solve js
      let empty := price f none js
      let warm := price f (some a) js
      let d := credit (some a)
      unless warm == 27*n && empty == min (41*n) (warm+d) && empty-warm ≤ d do
        throw <| IO.userError "savings"
      IO.println s!"{a.val},{n},{d},{empty},{warm},{empty-warm},{f.common.marks.length}"
