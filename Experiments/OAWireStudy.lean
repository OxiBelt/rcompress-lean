import RCompress.Algorithms.Reservation.GrowingStream
import RCompress.Formats.Brotli.Fill
import RCompress.Formats.Brotli.Store

namespace Experiments.OAWireStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth

def run : IO Unit := do
  IO.println "kind,n,wire,splits,exact,counted,short,damaged"
  let some std := standard | throw <| IO.userError "standard"
  let src := ordinary std
  for n in [0,1,2,7,31,127,511,1024,4096,65536,65537] do
    let xs := List.replicate n (41 : UInt8)
    for kind in ["stored","coded"] do
      if kind == "coded" && n == 0 then continue
      let wire := if kind == "stored" then store xs else Uniform.fill 41 n
      let points := if n < 8 then List.range (wire.length+1) else
        [0,1,wire.length/2,wire.length-1,wire.length]
      let mut ok := 0
      let mut counted := 0
      let mut short := 0
      let mut damaged := 0
      for i in points do
        let parts := [wire.take i,[],wire.drop i]
        for pol in [Strategy.terminal,.minimax,.powers] do
          let q : Settings := ⟨pol,n⟩
          unless Growth.decode q std.context src false parts == some xs do
            throw <| IO.userError "output"
          ok := ok+1
          unless Growth.count q std.context src false parts == some n do
            throw <| IO.userError "size"
          counted := counted+1
          if 0 < n then
            unless (Growth.decode ⟨pol,n-1⟩ std.context src false parts).isNone do
              throw <| IO.userError "short"
            short := short+1
          unless (Growth.count q std.context src false (parts++[[0]])).isNone do
            throw <| IO.userError "extra"
          damaged := damaged+1
      IO.println s!"{kind},{n},{wire.length},{points.length},{ok},{counted},{short},{damaged}"

end Experiments.OAWireStudy
