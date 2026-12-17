import RCompress.Formats.Shared.Search.LocalMembership

namespace Experiments.LWMaskStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

def run : IO Unit := do
  let mut counts := Array.replicate 67714 0
  for n in [:65536] do
    let p : Parameter := ⟨n%65536,Nat.mod_lt _ (by decide)⟩
    let slots := cells p
    unless slots.length == 4 && slots.eraseDups.length == 4 do
      throw <| IO.userError "cells"
    for slot in slots do
      unless decide ((Mask.unpack slot).Allows p) do throw <| IO.userError "inverse"
      counts := counts.modify slot.val (·+1)
  IO.println "step,first,last,cells,owners,writes"
  for (i,j,n) in [(0,1,0),(1,2,65536),(2,130,512),(130,2178,32),(2178,67714,1)] do
    for q in [i:j] do
      unless counts[q]! == n do throw <| IO.userError "coverage"
    let step := if n > 0 then 65536/n else 0
    IO.println s!"{step},{i},{j-1},{j-i},{n},{(j-i)*n}"

end Experiments.LWMaskStudy
