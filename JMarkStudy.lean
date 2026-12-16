import RCompress.Algorithms.Waves.SuffixBitmap

open RCompress LZ Wave

def main : IO Unit := do
  IO.println "slots,updates,reads,nonempty,peak_bits"
  for slots in [0,1,2,5,16,64,65,128,257,258] do
    let mut q : Local.Marked Nat := .init slots
    let mut count := 0
    let mut peak := 0
    for i in [:1033] do
      let v := if i%9 < 3 || i%13 = 0 then [] else [i,i+1]
      q := q.push v
      unless q.marks < 2^slots do throw <| IO.userError "bound"
      if q.marks > 0 then peak := max peak (q.marks.log2+1)
      for d in [1:slots+1] do
        let yes := q.live d
        unless yes == !(q.rows.read [] d).isEmpty do throw <| IO.userError "ring"
        if yes then count := count+1
    IO.println s!"{slots},1033,{1033*slots},{count},{peak}"
