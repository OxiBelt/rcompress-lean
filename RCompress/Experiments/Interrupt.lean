import RCompress.Formats.Brotli.Resume.Ready
import RCompress.Pipeline.BrotliChunks
import RCompress.Formats.Brotli.Binary
import RCompress.Formats.Brotli.Fill

namespace RCompress.Experiments.Interrupt
open Wire Brotli

/-- The header ends at bit 78. The first ten octets contain two
    of the five literal bits and no complete instruction. -/
def five : Bytes :=
  let c := Uniform.fillCommand 5
  pack (false :: (Uniform.finalHeader 5 ++ Uniform.controls false ++
    Binary.header 256 65 66 ++ Uniform.leaf 704 (tagOf c) ++ Uniform.leaf 64 0 ++
    [false,true,false,true,false]))

def ready (c : Resume.Cursor) (n : Nat) :=
  ((List.range (n+1)).filter c.available).getLast?.getD 0

def snapshots (s : Standard) (raw : Bytes) (n : Nat) :=
  (List.range (raw.length+1)).map fun i =>
    let start := Resume.start s.context (ordinary s) false
    let c := Resume.fastFeed start n (raw.take i)
    (c.stage.produced,ready c n)

end RCompress.Experiments.Interrupt
