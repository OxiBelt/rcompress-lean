import RCompress.Formats.Gzip.CBankModel

open RCompress Gzip.Resume.Language

def main : IO Unit := do
  IO.println "class,states,first,last,samples"
  let mut base := 0
  for (k,id) in sizesByClass.zipIdx do
    let samples := min 1025 k
    for j in [:samples] do
      let i := base + (k-1)*j/(samples-1)
      let x := codebook.unrank i
      unless codebook.rank x == i && classId x == id do
        throw <| IO.userError "interval"
      if let .data q := unpackCode x then
        unless 0 < q.minimum && q.skip < 65536 && q.stage.m ≤ 2 do
          throw <| IO.userError "waiting"
    IO.println s!"{id},{k},{base},{base+k-1},{samples}"
    base := base+k
  unless base == codebook.count do throw <| IO.userError "count"
