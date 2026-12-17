import RCompress.Algorithms.Reservation.FullReplacement

namespace Experiments.OCWipeStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation RCompress.LZ.Reservation.Compact

def run : IO Unit := do
  IO.println "capacity,checks,oldCounts,fullEquality,cursorMatters"
  for w in [0,1,2,3,4,7,16,31,127,256,1008] do
    let mut tests := 0
    let mut old := 0
    let mut identical := 0
    let mut changed := 0
    for c in [0,w/2,w-1] do
      for used in [0,w/2,w] do
        let a : Ring := ⟨Array.replicate w 17,c,used⟩
        let b : Ring := ⟨Array.replicate w 99,c,w-used⟩
        for n in [w,w+1,3*w+7] do
          let data := (List.range n).map fun i => UInt8.ofNat (133*i+11)
          let x := a.load data
          let y := b.load data
          unless x == y && x.used == w do throw <| IO.userError "overwrite"
          if 1 < w then
            let z := Ring.load {b with cursor := Ring.next w c} data
            unless x.cursor != z.cursor do throw <| IO.userError "rotation"
            changed := changed+1
          if a.used != b.used then old := old+1
          identical := identical+1
          tests := tests+1
    IO.println s!"{w},{tests},{old},{identical},{changed}"

end Experiments.OCWipeStudy
