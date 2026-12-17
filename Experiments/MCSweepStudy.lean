import RCompress.Formats.Brotli.Segmentation.ParallelPopcount

namespace Experiments.MCSweepStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Joint

def run : IO Unit := do
  IO.println "height,groupWidth,parallelGroups,masks,checks,combined"
  let mut masks := [0,(Nat.shiftLeft 1 8192)-1]
  let mut s := Joint.front 0
  for _ in [:38] do
    masks := s::masks
    s := Joint.iterate s
  for h in [:14] do
    let width := 2^h
    let n := 8192/width
    let mut sum := 0
    for m in masks do
      let v := Joint.sweep m n h
      for i in [:n] do
        let answer := Joint.field width i v
        unless answer == Joint.weight h (m >>> (width*i)) do throw <| IO.userError "group"
        sum := sum+answer
    IO.println s!"{h},{width},{n},{masks.length},{masks.length*n},{sum}"

end Experiments.MCSweepStudy
