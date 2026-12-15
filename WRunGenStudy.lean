import RCompress.Algorithms.Waves.RunGeneration

open RCompress LZ LZ.Wave Shortcut.Bands

namespace WRunGenStudy

def test (n : Nat) : IO Unit := do
  let mut pushes := 0
  let mut peak := 0
  let mut tested := 0
  let mut exact := 0
  for d in [1,2,3,7,16,23,32,47,64,127,257,1024,4096] do
    for cap in [d,d+1,2*d,3*d-1,15*d,255*d,4096] do
      let (runs,amount) := generate measure cap d n (0,0)
      let predicted := if n == 0 then 0 else min (cap/d) (rounds d n)
      unless amount == n && runs == predicted do throw <| IO.userError "size"
      if n ≤ 512 then
        let actual := (generate (fun rs r => r::rs) cap d n []).reverse
        unless actual == bands cap d n && expand actual == Shortcut.copy cap d n do
          throw <| IO.userError "spelling"
        exact := exact+1
      tested := tested+1
      pushes := pushes+runs
      peak := max peak runs
  IO.println s!"{n},{tested},{exact},{pushes},{peak}"

end WRunGenStudy

def main : IO Unit := do
  IO.println "length,cases,fully_expanded,run_callbacks,peak_callbacks"
  for n in (List.range 33)++[64,128,257,258,511,512,65535,131072,2^32,2^64,2^128+1] do
    WRunGenStudy.test n
