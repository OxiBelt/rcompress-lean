import RCompress.Formats.Deflate.Learned.DistanceCharge

open RCompress Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "symbol,base,limit,extra,distances,dense_fee"
  for (band,i) in offsets.zipIdx do
    let expected := charge Dynamic.dense i
    let mut count := 0
    for d in [band.base:band.last+1] do
      unless symbol d == i && extra i == band.width &&
          Reprice.fromDistance Dynamic.dense.distances.toArray 77 d == expected &&
          Reprice.offsetFee Dynamic.dense.distances.toArray 77 d == expected do
        throw <| IO.userError "rate"
      count := count+1
    IO.println s!"{i},{band.base},{band.last},{extra i},{count},{expected}"
