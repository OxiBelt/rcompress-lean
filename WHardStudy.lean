import RCompress.Algorithms.Waves.SetupExplosion

open RCompress LZ LZ.Wave Shortcut.Bands Setup

def main : IO Unit := do
  IO.println "jobs,history,expanded,points,minimum_regret"
  for n in [:10] do
    let ts := Binary.source n
    let cap := 2*2^n
    let p : Limits := ⟨max cap 4,3,max cap 4⟩
    let h : Bytes := [1,2,3,4]
    let some out := decode p h ts | throw <| IO.userError "valid"
    let js := jobs 1 cap ts
    let rows := solve 3 5 js
    unless rows.length == 2^n && js == Binary.data n do throw <| IO.userError "size"
    let mut first := []
    for x in rows do
      unless x.first+x.last+1 == 2^n && !first.contains x.first do
        throw <| IO.userError "price"
      first := x.first::first
      let tape := Setup.bind ts x.flags
      unless (tape.foldl (Setup.issue (fun acc o => o::acc) cap) []).reverse ==
          Shortcut.program cap ts do throw <| IO.userError "commands"
    let best := robust 3 5 js
    unless best.peak == (2^n)/2 do throw <| IO.userError "robust"
    IO.println s!"{n},{cap},{out.length},{rows.length},{best.peak}"
