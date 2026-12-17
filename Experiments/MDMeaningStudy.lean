import RCompress.Formats.Brotli.Segmentation.OwnedRewrite

namespace Experiments.MDMeaningStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Lane

def run : IO Unit := do
  IO.println "kind,every,length,lanes,partialGroup,changed"
  for (op,u) in [Rewrite.ferment,.shift 1,.shift 32768].zipIdx do
    for mode in [false,true] do
      for n in [1:32] do
        let mut count := 0
        let mut short := 0
        for seed in [:64] do
          let xs := (List.range n).map fun i => UInt8.ofNat (seed*7+i*43+seed*i)
          let direct := applyUnits op mode xs
          let starts := flags op 0 xs
          for i in [:n] do
            let j := Lane.owner starts i
            let tail := xs.drop j
            let u := amount op tail
            let part := tail.take u
            let word := emit op mode (j == 0) part
            unless j ≤ i && i-j < u && direct[i]? == word[i-j]? do
              throw <| IO.userError "owner"
            if direct[i]? != xs[i]? then count := count+1
            if u > part.length then short := short+1
        IO.println s!"{u},{mode},{n},{n*64},{short},{count}"

end Experiments.MDMeaningStudy
