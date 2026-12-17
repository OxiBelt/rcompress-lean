import RCompress.Formats.Brotli.Segmentation.PopulationCounts

namespace Experiments.MCCountStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Joint

def run : IO Unit := do
  IO.println "height,checkedBits,patterns,aggregate,maximum"
  let mut current := front 0
  let mut rows := [0,1,(Nat.shiftLeft 1 Joint.cap)-1]
  for _ in [:38] do
    rows := current::rows
    current := Joint.iterate current
  for h in [:14] do
    let mut total := 0
    let mut peak := 0
    for m in rows do
      let count := Joint.weight h m
      unless (support (2^h) m).length == count do throw <| IO.userError "count"
      total := total+count
      peak := max peak count
    IO.println s!"{h},{2^h},{rows.length},{total},{peak}"

end Experiments.MCCountStudy
