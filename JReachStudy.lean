import RCompress.Formats.Deflate.Learned.DistanceHistory
import RCompress.Formats.Deflate.Learned.LearnedEnabled

open RCompress LZ Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "book,cap,literal,copy,active_distances,lengths,maximum"
  let models := [trained [],trained [.lit 0],trained [.copy 2 3],trained [.lit 1,.copy 6 16,.copy 8193 258],
    trained [.copy 32768 257],Learned.dense,Extreme.model]
  for (b,k) in models.zipIdx do
    let bytes := (List.range 256).any (fun i => b.enabled (.lit (UInt8.ofNat i)))
    let distances := (List.range' 1 32768).filter (fun d => 0 < Learned.width b.books (symbol d))
    for cap in [0,1,2,4,5,6,32,8192,8193,24576,24577,32768] do
      let present := distances.filter (· ≤ cap)
      let supports := Reach.active b cap
      let sizes := (List.range 261).filter supports
      let d := present.headD 0
      let expected := ([1].filter (fun _ => bytes)) ++
        (List.range' 3 256).filter (fun n => 0 < d && b.enabled (.copy d n))
      unless Reach.letters b == bytes && Reach.copies b cap == !present.isEmpty &&
          sizes == expected do throw <| IO.userError "availability"
      IO.println s!"{k},{cap},{bytes},{!present.isEmpty},{present.length},{sizes.length},{sizes.getLast?.getD 0}"
