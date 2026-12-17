import RCompress.Formats.Container.Rolling.ScheduledContent
import RCompress.Experiments.Interrupt

namespace Experiments.OEDecodeStudy

open RCompress RCompress.Container.Rolling RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "cut,claims,attempts,partial,complete,refusals,identical"
  let some std := Brotli.standard | throw <| IO.userError "tables"
  let raw := Experiments.Interrupt.five
  let kind := Container.Kind.data .whole ⟨false,none⟩
  for cut in [0:raw.length+1] do
    let mut tries := 0
    let mut yes := 0
    let mut complete := 0
    let mut failed := 0
    for claim in [0:6] do
      for policy in [Strategy.terminal,.minimax,.powers] do
        for first in [Container.Codec.br claim,.shared claim [],.raw,.keep claim] do
          let mut running : Running := none
          let mut live : Container.Live := none
          let mut left := 5
          for (input,c) in [(raw.take cut,first),(raw.drop cut,Container.Codec.keep (5-claim))] do
            tries := tries+1
            match Container.Rolling.decodeItem policy {} std {} 5 kind running left input c,
                Container.decodeItem {} std {} 5 kind live left input c with
            | some (x,a),some (y,b) =>
              unless a == b && a.length ≤ left && stopped x == Container.stopped y do
                throw <| IO.userError "codec"
              running := x
              live := y
              left := left-a.length
              yes := yes+1
            | none,none =>
              failed := failed+1
              break
            | _,_ => throw <| IO.userError "refusal"
          if left == 0 && stopped running then complete := complete+1
    IO.println s!"{cut},6,{tries},{yes},{complete},{failed},{yes+failed}"

end Experiments.OEDecodeStudy
