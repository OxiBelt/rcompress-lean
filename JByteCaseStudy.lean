import RCompress.Formats.Deflate.Learned.LearnedByteChoices

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned
def main : IO Unit := do
  IO.println "case,width,bit_points,byte_points,displaced,max_bits,max_issues"
  for ((b,r),id) in [(Round.studyBook,Round.request),(Seeded.studyBook,Seeded.request),
      (Seven.studyBook,Seven.request),(Learned.dense,Round.request)].zipIdx do
    for w in [1,2,3,4,8,16] do
      let rows := product b {r with width := w}
      let xs := Joint.Oracle.pareto rows
      let ys := Joint.Oracle.pareto (rows.map roundPrice)
      let mut displaced := 0
      let mut bits := 0
      let mut saved := 0
      for p in xs do
        let better := rows.filter fun q => (roundPrice p).1 == (roundPrice q).1 && q.2 < p.2
        unless better.isEmpty == ys.contains (roundPrice p) do throw <| IO.userError "loss"
        if !better.isEmpty then displaced := displaced+1
        for q in better do
          unless p.1 < q.1 && q.1-p.1 ≤ 7 do throw <| IO.userError "gap"
          bits := max bits (q.1-p.1)
          saved := max saved (p.2-q.2)
      IO.println s!"{id},{w},{xs.length},{ys.length},{displaced},{bits},{saved}"
