import RCompress.Formats.Shared.Compile
import RCompress.Formats.Shared.Search.StaticMinimum

namespace Experiments.LWCodeStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "builtin"
  let ids := List.range 255
  let recipes : Recipes := ⟨[[60],[62]],
    ids.map (fun i => if i < 224 then ⟨0,1,if i < 192 then 22 else 21⟩
      else ⟨2,2,UInt8.ofNat (i%21)⟩),
    ids.map fun i => if i < 224 then (32768+8191*i)%65536 else 0⟩
  IO.println "depth,population,recipes,slots,empty,earlier,misses,classes"
  for depth in [1,2,4,6] do
    let ws : Words := ⟨UInt8.ofNat depth :: List.replicate 27 0,
      (List.range (2^depth)).flatMap fun i => [240,UInt8.ofNat (i%8),0,UInt8.ofNat (i%23)]⟩
    let f : Shared.File := ⟨[0,1],[ws],[recipes],[⟨0,0⟩],none⟩
    let some read := Shared.File.read false f.put | throw <| IO.userError "read"
    let some [d] := (read.compile s).order 0 | throw <| IO.userError "binding"
    let table := Shared.Search.compile fewer d 4
    let mut earlier := 0
    let mut empty := 0
    for id in [:d.capacity 4] do
      let some out := d.get 4 id | throw <| IO.userError "reference"
      let some found := Shared.Search.search table out | throw <| IO.userError "lost"
      unless found ≤ id && d.get 4 found == some out do throw <| IO.userError "value"
      if out.isEmpty then empty := empty+1
      if found < id then earlier := earlier+1
    for n in [:25] do
      unless (Shared.Search.search table (List.replicate (n+7) 0)).isNone do
        throw <| IO.userError "absent"
    IO.println s!"{depth},{2^depth},{d.transforms.size},{d.capacity 4},{empty},{earlier},25,{table.length}"

end Experiments.LWCodeStudy
