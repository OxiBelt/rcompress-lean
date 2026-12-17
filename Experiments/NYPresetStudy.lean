import RCompress.Algorithms.Reservation.GrowthDictionaries

namespace Experiments.NYPresetStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "distance,history,output,wire,tests,positive,missing,insufficient,suffix"
  for d in [1,2,3,4,7,16,31,64,127,256,1024] do
    let dict := (List.range d).map fun j => UInt8.ofNat (13*j+j/7)
    let toks := [Token.copy d 7,.lit 89,.copy 3 17,.copy 1 258]
    let .ok (out,_) := feed Deflate.limits (LZ.start Deflate.limits dict 283) toks |
      throw <| IO.userError "bad source"
    let wire := Zlib.wrap (some dict) 2 out (Deflate.select out toks)
    let tail : Bytes := [0,255]
    let mut tests := 0
    for policy in [Strategy.terminal,.minimax,.powers] do
      for width in [0,1,2,4,128] do
        unless Wrapped.read policy width 8 (some dict) 283 (wire++tail) == some (out,tail) &&
            Wrapped.decode policy width 8 (some dict) 283 wire == some out &&
            (Wrapped.decode policy width 8 none 283 wire).isNone &&
            (Wrapped.decode policy width 8 (some dict) 282 wire).isNone do
          throw <| IO.userError "wrap"
        tests := tests+1
    IO.println s!"{d},{dict.length},{out.length},{wire.length},{tests*4},{tests},{tests},{tests},{tests}"

end Experiments.NYPresetStudy
