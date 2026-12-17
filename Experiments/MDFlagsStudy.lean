import RCompress.Formats.Brotli.Segmentation.UnitStarts

namespace Experiments.MDFlagsStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Lane

def run : IO Unit := do
  IO.println "kind,length,words,cuts,unaligned,resetErrors,carryErrors"
  for (op,k) in [Rewrite.ferment,.shift 17].zipIdx do
    for n in [:32] do
      let mut cross := 0
      let mut reset := 0
      for seed in [:256] do
        let xs := (List.range n).map fun i => UInt8.ofNat (seed+17*i+11*i*i+seed*i)
        let whole := flags op 0 xs
        for i in [:n+1] do
          let p := xs.take i
          let a := flags op 0 p
          let b := xs.drop i
          let q := ending op 0 p
          unless a++flags op q b == whole do throw <| IO.userError "carry"
          if q > 0 then cross := cross+1
          if a++flags op 0 b != whole then reset := reset+1
      IO.println s!"{k},{n},256,{256*(n+1)},{cross},{reset},0"

end Experiments.MDFlagsStudy
