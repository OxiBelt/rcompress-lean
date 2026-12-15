import RCompress.Algorithms.Waves.SetupBalance

open RCompress LZ LZ.Wave Shortcut.Bands.Setup Balance

namespace WBalanceStudy

def build (kind : Nat) : Nat → List Nat
  | 0 => []
  | n+1 =>
    let xs := build kind n
    let a := match kind with
      | 0 => 1
      | 1 => xs.sum+1
      | 2 => xs.sum/2+1
      | _ => (n*7+13)%(xs.sum+1)+1
    a::xs

def test (kind n : Nat) : IO Unit := do
  let ws := build kind n
  let js := system ws
  let total := ws.sum
  let mut checks := 0
  let values := if n ≤ 9 then List.range (total+1)
    else [0,1,total/7,total/3,total/2,total/2+1,total-1,total]
  let explicit := if n ≤ 9 then points js 3 5 else []
  for k in values do
    let mask := digits k ws
    unless loss js 3 mask == k && loss js 5 mask == total-k &&
        (n > 9 || explicit.contains (k,total-k)) do throw <| IO.userError "digits"
    checks := checks+1
  let optimum := worst js 3 5 (balance ws)
  unless optimum == (total+1)/2 && (n > 9 || (robust 3 5 js).peak == optimum) do
    throw <| IO.userError "minimax"
  IO.println s!"{kind},{n},{total+1},{explicit.length},{checks},{optimum}"

end WBalanceStudy

def main : IO Unit := do
  IO.println "family,length,logical_points,listed_points,selected,peak"
  for k in [:4] do
    for n in (List.range 10)++[12,16,24,32,64,128,256] do WBalanceStudy.test k n
