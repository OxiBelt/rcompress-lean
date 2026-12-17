import RCompress.Algorithms.Reservation.BinaryPredecessor
import RCompress.Algorithms.Reservation.ReserveMatch

namespace Experiments.NWMatchStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer

def run : IO Unit := do
  IO.println "window,tapeStates,tokens,literals,copies,invalid,overlap,ringToOutput"
  for w in [0,1,2,3,4,7,8,15,16,31,64,257,32768] do
    let p : Limits := ⟨w,3,258⟩
    let mut states := 0
    let mut tests := 0
    let mut literal := 0
    let mut copies := 0
    let mut overlapping := 0
    let mut crossed := 0
    for n in [0,1,3,7,17,32,67] do
      let prior := (List.range n).map fun j => UInt8.ofNat (2*j+3)
      let a := Buffer.start (Inverse.Binary.schedule w) prior
      for pending in [0,1,3,4,9,31] do
        let added := (List.range pending).map fun j => UInt8.ofNat (5*j+11)
        let h := prior++added
        let t := (stage a).append added
        states := states+1
        let dists := [0,1,2,3,4,pending,pending+1,w,w+1,n+pending,n+pending+1]
        let ts := [Token.lit 0,.lit 255] ++ dists.flatMap fun d =>
          [0,1,2,3,4,7,11,21,258,259].map (Token.copy d)
        for tok in ts do
          let got := Buffer.step p t tok
          unless got == (step? p h tok).map t.append do throw <| IO.userError "invalid match"
          tests := tests+1
          if got.isSome then
            match tok with
            | .lit _ => literal := literal+1
            | .copy d k =>
              copies := copies+1
              if d < k then overlapping := overlapping+1
              if pending < d && d < pending+k then crossed := crossed+1
    IO.println s!"{w},{states},{tests},{literal},{copies},{tests-literal-copies},{overlapping},{crossed}"

end Experiments.NWMatchStudy
