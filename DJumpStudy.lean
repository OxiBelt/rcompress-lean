import RCompress.Algorithms.Waves.DirectJump

open RCompress LZ LZ.Wave Direct

namespace DJumpStudy

def test (w : Nat) : IO Unit := do
  let mut tests := 0
  let mut free := 0
  let mut charged := 0
  let mut bands := 0
  let mut steps := 0
  for d in [1:w+3] do
    for i in [1:w+1] do
      let a : Carry := ⟨7,i⟩
      for n in (List.range (w+2))++[2*w-1,2*w,2*w+1,64,258] do
        let b := jump a (min w d) n
        let full := List.replicate n (Op.back d)
        unless b == scan w a full && b == jump (jump a (min w d) (n/2)) (min w d) (n-n/2) do
          throw <| IO.userError "jump"
        tests := tests+1
        if b.issued == 7 then free := free+1
        charged := charged+b.issued-7
      for cap in [d,w,2*w] do
        let n := 3*w+5
        let b := Shortcut.Bands.generate (stride w) cap d n a
        unless b == scan w a (Shortcut.copy cap d n) do throw <| IO.userError "grouped"
        bands := bands+(Shortcut.Bands.bands cap d n).length
        steps := steps+n
  IO.println s!"{w},{tests},{free},{charged},{bands},{steps}"

end DJumpStudy

def main : IO Unit := do
  IO.println "width,transfers,entirely_free,additional_issues,periodic_runs,periodic_positions"
  for w in [1,2,3,4,5,7,8,13,16,24,32] do DJumpStudy.test w
