import RCompress.Formats.Deflate.Learned.LearnedUnsupportedOrder

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned
def main : IO Unit := do
  let b := Skyline.Unsaturated.studyBook
  let original := trained [.lit 0,.copy 1 4,.copy 2 4,.copy 3 4,.copy 3 4,.copy 3 4,.copy 3 4]
  unless original.fields == b.fields do throw <| IO.userError "header"
  IO.println "cap,dist1_issues,dist2_issues,dist3_issues,full_points,pruned_points,missed_17_1"
  for c in [3:13] do
    let r := JointFixed.Request.full [0,0,0] [0,0,0,0] 7 4 c
    let all := byteOracle b r
    let subset := ((paths b r).filter Skyline.Unsaturated.keep).flatMap fun ts =>
      (Rebase.routes c ts [Direct.mode 4]).map (fun us => ((b.raw ts).length,us.length))
    let selected := Joint.Oracle.pareto subset
    let lost := all.contains (17,1) && !(selected.contains (17,1))
    let cost (i : Nat) := Direct.Period.cost 4 c [.copy i 4]
    unless lost == (c == 4 || c == 5) do throw <| IO.userError "guard"
    IO.println s!"{c},{cost 1},{cost 2},{cost 3},{all.length},{selected.length},{lost}"
