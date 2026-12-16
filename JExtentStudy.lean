import RCompress.Formats.Deflate.Learned.DistanceHistory
import RCompress.Formats.Deflate.Learned.LearnedHorizon

open RCompress LZ Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "book,cap,enabled_lengths,slots,hooks,max_observed"
  let models := [trained [],trained [.lit 0],trained [.copy 2 3],trained [.lit 1,.copy 6 16,.copy 8193 258],
    trained [.copy 32768 257],Learned.dense,Extreme.model]
  for (b,k) in models.zipIdx do
    for cap in [0,1,2,4,5,6,32,8192,8193,24576,24577,32768] do
      let xs := Reach.sizes b cap
      let bound := Reach.radius b cap
      unless bound == xs.getLast?.getD 0 && bound ≤ 258 do throw <| IO.userError "maximum"
      let h := List.replicate 16 (0 : UInt8)
      let r : Learned.Request := ⟨h,h,1,16,4,cap⟩
      let tokens := ((List.range' 16 16).flatMap r.work.restricted.edges).filter b.enabled
      let observed := (tokens.map Token.size).foldl max 0
      unless observed ≤ bound && tokens.all (fun t => xs.contains t.size) do
        throw <| IO.userError "extent"
      IO.println s!"{k},{cap},{xs.length},{bound},{tokens.length},{observed}"
