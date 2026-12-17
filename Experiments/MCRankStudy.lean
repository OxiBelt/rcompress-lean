import RCompress.Formats.Brotli.Segmentation.ComponentProducts

namespace Experiments.MCRankStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Joint

def run : IO Unit := do
  IO.println "bytes,individualProduct,paired,missing,shift145,ferment21,common"
  let mut cur := Joint.front 0
  for n in [:32] do
    let sa := states 4 n
    let fb := states 3 n
    let count := Joint.pop 13 cur
    let lost := sa.length*fb.length-count
    let possible := cur.testBit (Joint.join 145 21)
    unless !possible && (n < 25 || lost == 129) &&
        (n != 27 || (sa.contains 145 && fb.contains 21)) do
      throw <| IO.userError "counterexample"
    IO.println s!"{n},{sa.length*fb.length},{count},{lost},{sa.contains 145},{fb.contains 21},{possible}"
    cur := Joint.iterate cur

end Experiments.MCRankStudy
