import RCompress.Formats.Brotli.Snapshots.SmallWeight
import RCompress.Formats.Brotli.Snapshots.PathWitness

namespace Experiments.MJRealStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Ordinal

open RCompress.Brotli.Snapshots.Ordinal.Peak

def run : IO Unit := do
  let t := Ordinal.get (Ordinal.compile 31)
  IO.println "length,state,target,bytes,rank,encoderReads,decoderReads,peak"
  for n in [0,1,2,3,4,5,6,7,8,15,24,29,30,31] do
    for k in [:12] do
      let q := Snapshots.state k
      for (side,key) in [Side.encoder,.decoder].zipIdx do
        let xs := Peak.worst side n q
        let i := rank t q xs
        let result := Ordinal.traverse t n q i
        let bill := costs n q xs
        let limit := peak side n q
        unless xs.length == n && side.price bill == limit && bill.2 == result.2 &&
            result.1 == some (Snapshots.observe q xs) do throw <| IO.userError "witness"
        let bytes := String.intercalate "." (xs.map toString)
        IO.println s!"{n},{k},{key},{bytes},{i},{bill.1},{bill.2},{limit}"

end Experiments.MJRealStudy
