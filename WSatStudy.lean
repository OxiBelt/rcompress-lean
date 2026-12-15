import RCompress.Algorithms.Waves.ShortcutLimit

open RCompress RCompress.LZ LZ.Wave

namespace WSatStudy

def test (w : Nat) : IO Unit := do
  let mut trials := 0
  let mut highest := 0
  let mut lower := 0
  let mut changed := 0
  for d in [1:max 5 (w+2)] do
    for n in [0,1,d-1,d,d+1,w,2*w+3,258].eraseDups do
      let needed := Shortcut.need w n d
      highest := max highest needed
      if needed < 2*w-2 then lower := lower+1
      let xs := [Token.lit 0,.copy d n,.lit 1,.copy 2 5]
      let reference := Shortcut.program 1024 xs
      let small := Shortcut.reduced w 1024 xs
      unless small.map (Shortcut.clip w) == reference.map (Shortcut.clip w) &&
          execute (List.replicate d 65) small == execute (List.replicate d 65) reference do
        throw <| IO.userError "meaning"
      if small != reference then changed := changed+1
      for cap in [0,needed-1,needed,needed+1,2*w-2].eraseDups do
        let segment := Shortcut.copy cap d (min w n)
        unless (compile segment).all ready == (needed ≤ cap) do throw <| IO.userError "minimal"
        trials := trials+1
  unless highest == 2*w-2 do throw <| IO.userError "envelope"
  IO.println s!"{w},{trials},{highest},{lower},{changed}"

end WSatStudy

def main : IO Unit := do
  IO.println "width,threshold_tests,max_required,lower_than_ceiling,different_real_offsets"
  for w in [0,1,2,3,4,5,7,8,9,15,16,17,24,31,32,33,64] do WSatStudy.test w
