import RCompress.Algorithms.Waves.DirectCarry

open RCompress LZ LZ.Wave

namespace DUnitStudy

def all : Nat → List (List Op)
  | 0 => [[]]
  | n+1 => (all n).flatMap fun xs =>
    [Op.byte 5,.back 1,.back 2,.back 3,.back 4].map (·::xs)

def test (n w : Nat) : IO Unit := do
  let mut inside := 0
  let mut total := 0
  let mut operations := 0
  let mut used := 0
  for xs in all n do
    let fits := Wave.fits (Direct.mode w) xs
    let final := Direct.scan w (Direct.start w) xs
    unless fits == (n != 0 && Direct.accepts w 0 xs) &&
        fits == (final.issued == 1) && 0 < final.used && final.used ≤ w do
      throw <| IO.userError "direct"
    if fits then inside := inside+1
    total := total+1
    operations := operations+final.issued
    used := used+final.used
  IO.println s!"{n},{w},{total},{inside},{operations},{used}"

end DUnitStudy

def main : IO Unit := do
  IO.println "length,width,programs,single_issue,scan_issues,used_sum"
  for n in [:7] do
    for w in [1:7] do DUnitStudy.test n w
