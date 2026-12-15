import RCompress.Algorithms.Waves.CeilingClasses

open RCompress LZ.Wave Rebase.Bounds

namespace WClassStudy

def test (w d : Nat) : IO Unit := do
  let stop := 37
  let mut pairs := 0
  let mut hits := 0
  let mut total := 0
  let mut widest := 0
  for n in [1:25] do
    let observations := ((List.range' d (stop-d)).map fun c =>
      (c,view w n d c,anchor w n d c,nextChange w n d c stop))
    let mut count := 0
    for (c,x,lo,hi) in observations do
      unless d ≤ lo && lo ≤ c && c < hi && hi ≤ stop do throw <| IO.userError "range"
      if c == lo then count := count+1
      widest := max widest (hi-lo)
      for (y,z,key,_) in observations do
        unless (x == z) == decide (lo ≤ y ∧ y < hi) && (x == z) == (key == lo) do
          throw <| IO.userError "interval"
        pairs := pairs+1
        if x == z then hits := hits+1
    unless count == 1+(min w n-1)/d do throw <| IO.userError "class count"
    total := total+count
  IO.println s!"{w},{d},{pairs},{hits},{total},{widest}"

end WClassStudy

def main : IO Unit := do
  IO.println "width,distance,pairs,equal_pairs,classes,widest_interval"
  for w in [0,1,2,3,4,5,6,7,8,10,12,15,16] do
    for d in [1:14] do WClassStudy.test w d
