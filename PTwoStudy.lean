import RCompress.Algorithms.Waves.TwoSamples

open RCompress LZ LZ.Wave Direct Shape

namespace PTwoStudy

def test (w cap : Nat) : IO Unit := do
  let mut total := 0
  let mut accepted := 0
  let mut recovered := 0
  let mut one := 0
  let mut two := 0
  let mut cells := 0
  for d in [1:cap+1] do
    for e in [1:cap+1] do
      for n in [1,2,3,4,6,w,w+1,2*w+1,258] do
        let pass := Shape.check w cap n d e
        let tests := fun i => decide (Better (act w cap n d i) (act w cap n e i))
        let (i,j) := ends w cap n d e
        let full := (List.range' 1 w).all tests
        unless full == pass && 0 < i && i ≤ w && 0 < j && j ≤ w do
          throw <| IO.userError "samples"
        if pass then
          accepted := accepted+1
          if !decide (Reaches w cap n d e) then recovered := recovered+1
        if tests i && !pass then one := one+1
        if tests j && !pass then two := two+1
        cells := cells+(if i == j then 1 else 2)
        total := total+1
  IO.println s!"{w},{cap},{total},{accepted},{recovered},{one},{two},{cells},{total*w}"

end PTwoStudy

def main : IO Unit := do
  IO.println "width,cap,cases,safe,recovered,first_alone_wrong,second_alone_wrong,distinct_probes,full_positions"
  for w in [1,2,3,4,5,6,7,8,12,16,24] do
    for cap in [w,2*w-2,2*w,3*w] do PTwoStudy.test w cap
