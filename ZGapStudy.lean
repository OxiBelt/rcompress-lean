import RCompress.Formats.Zstd.Joint.ModelGap

open RCompress LZ Zstd Zstd.Joined Stored

def main : IO Unit := do
  IO.println "case,n,paths,lowest_bits,bit_ties,min_bit_payload,best_payload,plain,after_escape"
  let witness := Experiments.HeaderThreshold.source
  let choices := [Gap.short,List.replicate 7 0] ++
    (List.range' 28 12).map (fun n => witness.take n)
  for (v,id) in choices.zipIdx do
    let raw := (selectBlock true v).payload.length
    let paths := LZ.enumerate Group.limits [] v
    let bits := ((paths.map BitPath.score).min?).getD 0
    let ties := paths.filter fun path => BitPath.score path == bits
    let price (ts : List Token) := (Stored.body ts).length
    let old := (ties.map price).min?.getD 0
    let best := (paths.map price).min?.getD 0
    for ts in paths do
      let n := price ts
      let core := BitPath.score ts / 8 + 4
      unless n ≤ core+BitPath.overhead v.length && (n ≥ raw || core ≤ n) &&
          (core ≥ v.length || ((Group.pool ts).length+7 ≤ v.length && Joined.count ts > 0)) do
        throw <| IO.userError "fee"
    IO.println s!"{id},{v.length},{paths.length},{bits},{ties.length},{old},{best},{raw},{min raw old - min raw best}"
