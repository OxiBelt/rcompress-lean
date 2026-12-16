import RCompress.Formats.Zstd.Joint.DenseRead

open RCompress Zstd Zstd.Joined.Stored.Compact.Layout

def main : IO Unit := do
  IO.println "width,slots,depth,addresses,scalar_comparisons,sorted_comparisons"
  for w in [8,16,31,32,64,127,128,133,134] do
    let a := table w
    let count := groups w
    let d := (count-1).log2+1
    let mut seen := 0
    let mut visits := 0
    for g in [:count] do
      let begin := start w g
      let top := start w (g+1)
      for n in [begin,begin+1,(top+begin)/2,top-2,top-1] do
        let q := recover w d a n
        let scan := (a.takeWhile (· ≤ n)).size
        unless q.group == g && scan == g+1 && placeRank w q == n &&
            decide (q.data.Fits (bounds w g)) do throw <| IO.userError "inverse"
        visits := visits+min count (scan+1)
        seen := seen+1
    IO.println s!"{w},{count},{d},{seen},{d*seen},{visits}"
