import RCompress.Formats.Brotli.Segmentation.EffectCycle

namespace Experiments.MECycleStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Lane

open Brotli.Segment.Lane.Pieces

def run : IO Unit := do
  IO.println "every,length,words,onceDifferent,twiceDifferent,notIdempotent,thirdMismatch"
  for every in [false,true] do
    let f := applyUnits .ferment every
    for n in [:32] do
      let mut first := 0
      let mut second := 0
      let mut toggle := 0
      for seed in [:512] do
        let xs := (List.range n).map fun i => UInt8.ofNat (seed+79*i*i+3*seed*i)
        let a := f xs
        let b := f a
        unless f b == a && flags .ferment 0 a == flags .ferment 0 xs do
          throw <| IO.userError "period"
        if a != xs then first := first+1
        if b != xs then second := second+1
        if b != a then toggle := toggle+1
      IO.println s!"{every},{n},512,{first},{second},{toggle},0"

end Experiments.MECycleStudy
