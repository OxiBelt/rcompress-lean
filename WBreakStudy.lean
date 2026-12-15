import RCompress.Algorithms.Waves.HistoryBreakpoints

open RCompress LZ LZ.Wave Rebase.Bounds

namespace WBreakStudy

def test (w : Nat) : IO Unit := do
  let mut earlier := 0
  let mut saved := 0
  let mut maxKeys := 0
  let mut rows := 0
  let mut cases := 0
  let mut dominant := 0
  for d in [1:max 2 (w+2)] do
    let ts : List Token := [.copy d (2*w+3),.copy 1 (w+1)]
    let high := max d (2*w-2)
    let stop := ceilingFor w ts
    let ks := keys w high ts
    unless ks.length ≤ max w 1 && ks == keys w stop ts &&
      signature w stop ts == signature w high ts do throw <| IO.userError "ceiling"
    if stop < high then earlier := earlier+1
    saved := saved+(high-stop)
    if ks.length == max w 1 then dominant := dominant+1
    maxKeys := max maxKeys ks.length
    rows := rows+ks.length
    cases := cases+1
  for hi in [0,1,w/2,w,w+1,2^32] do
    let ts : List Token := [.copy 1 (max w 1)]
    unless (keys w hi ts).length == min (max w 1) hi do throw <| IO.userError "sharp"
  IO.println s!"{w},{cases},{rows},{maxKeys},{dominant},{earlier},{saved}"

end WBreakStudy

def main : IO Unit := do
  IO.println "width,cases,keys,maximum,at_bound,shorter_range,eliminated_caps"
  for w in (List.range 33)++[48,64,96,127,128,192,256] do WBreakStudy.test w
