import RCompress.Algorithms.Waves.SetupRobust

open RCompress LZ LZ.Wave Shortcut.Bands Setup

namespace WGuardStudy

def flags : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (flags n).flatMap (fun xs => [false::xs,true::xs])

def test (ts : List Token) (id cap : Nat) : IO Unit := do
  let js := jobs 1 cap ts
  let fs := flags js.length
  let mut checked := 0
  let mut points := 0
  let mut wins := 0
  let mut excess := 0
  let mut worstCase := 0
  for l in [:5] do
    for h in [l:11] do
      let z := robust l h js
      let rows := solve l h js
      let rates := List.range' l (h-l+1)
      let codes := Setup.bind ts z.flags
      unless (codes.foldl (Setup.issue (fun xs x => x::xs) cap) []).reverse ==
          Shortcut.program cap ts do throw <| IO.userError "tape"
      for rate in rates do
        unless loss js rate z.flags ≤ z.peak do throw <| IO.userError "bound"
      for alt in fs do
        let actual := rates.map fun t => loss js t alt
        unless actual.any (fun a => z.peak ≤ a) && rows.any (fun row =>
          rates.all (fun r => cost js r row.flags ≤ cost js r alt)) do
          throw <| IO.userError "cover"
        checked := checked+1
      let midpoint := worst js l h (adapt js ((l+h)/2))
      if z.peak < midpoint then wins := wins+1
      excess := excess+midpoint-z.peak
      worstCase := max worstCase z.peak
      points := points+rows.length
  IO.println s!"{id},{cap},{checked},{points},{wins},{excess},{worstCase}"

end WGuardStudy

def main : IO Unit := do
  IO.println "case,ceiling,mask_checks,efficient,strict_midpoint,regret_reduction,max_regret"
  let data : List (List Token) :=
    [[],[.copy 3 3,.copy 3 3],[.copy 1 5,.copy 3 19,.copy 5 25],
      [.copy 2 3,.lit 4,.copy 5 19,.copy 1 9,.copy 3 10,.copy 4 23],
      List.replicate 6 (.copy 3 3)]
  for (ts,i) in data.zipIdx do
    for cap in [5,7,10,14,25] do WGuardStudy.test ts i cap
