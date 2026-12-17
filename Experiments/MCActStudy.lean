import RCompress.Formats.Brotli.Segmentation.ProductAction

namespace Experiments.MCActStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Joint

def run : IO Unit := do
  IO.println "bytes,samples,pairs,shift,ferment"
  for n in [:32] do
    let mut seen : Array Nat := #[]
    for i in [:512] do
      let bytes := (List.range n).map fun j =>
        UInt8.ofNat ((i/(2^(j%8)))*127+19*i+199*j+3*i*j)
      let actual := Joint.serial bytes
      unless actual == paired bytes && actual / 27 == Segment.summary (.shift 65535) bytes &&
          actual%27 == Segment.summary .ferment bytes do throw <| IO.userError "code"
      seen := seen.push actual
    let values := seen.toList.eraseDups
    let a := (values.map (·/27)).eraseDups
    let b := (values.map (·%27)).eraseDups
    IO.println s!"{n},{seen.size},{values.length},{a.length},{b.length}"

end Experiments.MCActStudy
