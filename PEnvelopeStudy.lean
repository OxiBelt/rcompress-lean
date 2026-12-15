import RCompress.Algorithms.Waves.GraphEnvelope

open RCompress LZ LZ.Wave Direct

namespace PEnvelopeStudy

def test (w cap : Nat) : IO Unit := do
  let mut tested := 0
  let mut approved := 0
  let mut missed := 0
  let mut bad := 0
  let mut early := 0
  for d in [1:cap+1] do
    for e in [1:cap+1] do
      for n in [1,2,3,4,6,w,w+1,2*w+1,258] do
        let pass := decide (Reaches w cap n d e)
        let acts := (List.range' 1 w).all fun i =>
          let start : Carry := ⟨1,i⟩
          decide (Better (Period.transfer w cap d n start) (Period.transfer w cap e n start))
        if pass && !acts then throw <| IO.userError "order"
        if pass then approved := approved+1
        if acts && !pass then missed := missed+1
        if d ≥ e && !acts then bad := bad+1
        if d < e && !acts then early := early+1
        tested := tested+1
  IO.println s!"{w},{cap},{tested},{approved},{missed},{bad},{early}"

end PEnvelopeStudy

def main : IO Unit := do
  IO.println "width,cap,pairs,certified,missed,farther_loses,nearer_loses"
  for w in [1,2,3,4,5,6,7,8,12,16,24] do
    for cap in [w,2*w-2,2*w,3*w] do PEnvelopeStudy.test w cap
