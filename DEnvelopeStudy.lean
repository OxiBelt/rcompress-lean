import RCompress.Algorithms.Waves.PeriodEnvelope

open RCompress LZ LZ.Wave Direct

namespace DEnvelopeStudy

def test (w : Nat) : IO Unit := do
  let mut examples := 0
  let mut current := 0
  let mut later := 0
  let mut hidden := 0
  let mut recovered := 0
  let tails := (List.range (w+1)).map testWord
  for d in [1:w+1] do
    for i in [1:w+1] do
      let a : Carry := ⟨9,i⟩
      let cap := 2*w
      for n in [1,2,3,w-1,w,w+1,2*w+3,258] do
        let actual := Period.transfer w cap d n a
        let simple := jump a (Period.steady w cap d) n
        let now := decide (simple.issued < actual.issued)
        for tail in tails do
          let x := scan w actual tail
          let y := scan w simple tail
          unless y.issued ≤ x.issued && x.issued ≤ y.issued+1 do throw <| IO.userError "envelope"
          let soon := decide (y.issued < x.issued)
          if now then current := current+1
          if soon then later := later+1
          if soon && !now then hidden := hidden+1
          if now && !soon then recovered := recovered+1
          examples := examples+1
  IO.println s!"{w},{examples},{current},{later},{hidden},{recovered}"

end DEnvelopeStudy

def main : IO Unit := do
  IO.println "width,scenarios,immediate_loss,final_loss,hidden_loss,recovered"
  for w in [1,2,3,4,5,7,8,13,16,24,32] do DEnvelopeStudy.test w
