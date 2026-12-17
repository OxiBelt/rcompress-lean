import RCompress.Algorithms.Reservation.GrowthVectors
import RCompress.Algorithms.Reservation.CompactWrapper

namespace Experiments.OCWrapStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "length,raw,gzip,zlib,roundTrips,shortCredit,damaged,concatenated,suffix"
  let license := (← IO.FS.readBinFile "LICENSE").data.toList
  for v in Reference.cases do
    let raw := Reference.raw v
    let xs := license.take v.size
    let n := xs.length
    let mut valid := 0
    let mut low := 0
    let mut bad := 0
    let mut concat := 0
    let mut suffix := 0
    for p in [Strategy.terminal,.minimax,.powers] do
      for width in [7,127,128,256] do
        let gz := Compact.Deflate.Archive.decode p width 8
        let z := Compact.Deflate.WrappedFile.decode p width 8 none
        unless gz n v.gz == some xs && z n v.zz == some xs &&
            Compact.Deflate.inflate p width 8 n raw == some xs do throw <| IO.userError "reference"
        valid := valid+3
        if n > 0 then
          unless (gz (n-1) v.gz).isNone && (z (n-1) v.zz).isNone do
            throw <| IO.userError "credit"
          low := low+2
        unless (gz n (v.gz.set (v.gz.length-1) (v.gz.getLast! ^^^ 1))).isNone &&
            (z n (v.zz.set (v.zz.length-1) (v.zz.getLast! ^^^ 1))).isNone do
          throw <| IO.userError "trailers"
        bad := bad+2
        unless gz (n+n) (v.gz++v.gz) == some (xs++xs) do throw <| IO.userError "series"
        concat := concat+1
        let rest : Bytes := [7,255]
        unless Compact.Deflate.Archive.read p width 8 n (v.gz++rest) == some (xs,rest) &&
            Compact.Deflate.WrappedFile.read p width 8 none n (v.zz++rest) == some (xs,rest) do
          throw <| IO.userError "suffix"
        suffix := suffix+2
    IO.println s!"{n},{raw.length},{v.gz.length},{v.zz.length},{valid},{low},{bad},{concat},{suffix}"

end Experiments.OCWrapStudy
