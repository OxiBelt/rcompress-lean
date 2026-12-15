import RCompress.Algorithms.Waves.PeriodJump

open RCompress LZ LZ.Wave Direct

namespace DPeriodStudy

def test (w : Nat) : IO Unit := do
  let mut checks := 0
  let mut lanes := 0
  let mut runs := 0
  let mut biased := 0
  let mut wrongCarry := 0
  let mut split := 0
  let mut improvement := 0
  for d in [1:w+2] do
    for cap in [d,2*d,w,2*w] do
      if cap < d then continue
      for n in [0,1,d,d+1,2*d,2*d+1,w+1,2*w+9,258] do
        let xs := Shortcut.copy cap d n
        let groups := (Shortcut.Bands.bands cap d n).length
        for i in [1:w+1] do
          let a : Carry := ⟨11,i⟩
          let got := Period.transfer w cap d n a
          let flat := jump a (Period.steady w cap d) n
          let raw := jump a (min w d) n
          unless got == scan w a xs && got == Shortcut.Bands.generate (stride w) cap d n a do
            throw <| IO.userError "transfer"
          if flat.issued != got.issued then biased := biased+1
          if flat != got then wrongCarry := wrongCarry+1
          if got.issued < raw.issued then improvement := improvement+1
          if n > Period.free w d a then split := split+1
          checks := checks+1
          lanes := lanes+n
          runs := runs+groups
  IO.println s!"{w},{checks},{lanes},{runs},{biased},{wrongCarry},{split},{improvement}"

end DPeriodStudy

def main : IO Unit := do
  IO.println "width,queries,operand_steps,run_steps,naive_count_errors,naive_state_errors,new_issue,strict_raw"
  for w in [1,2,3,4,5,7,8,11,16,24,32] do DPeriodStudy.test w
