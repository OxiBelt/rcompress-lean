import RCompress.Formats.Shared.Search.OperationClass

namespace Experiments.LWClassStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

def run : IO Unit := do
  IO.println "id,ops,shapes,cases,empty,shortened"
  for j in [:23] do
    let ps := if j ≤ 20 then [0] else [0,1,127,32767,32768,65535,65536,2097152]
    let mut seen : List Shared.Search.Class := []
    let mut empty := 0
    let mut shorter := 0
    for p in ps do
      let some op := sharedAction j p | throw <| IO.userError "id"
      let t : Transform := ⟨[33],op,[46,63]⟩
      let (c,q) := classify t
      if c ∉ seen then seen := c::seen
      for n in [:32] do
        let xs := (List.range n).map fun i => UInt8.ofNat (131*i+67)
        let ys := t.run xs
        unless c.atParam q == t && c.extent n == ys.length &&
          peel c.lead c.trail ys == some (op.run xs) do throw <| IO.userError "class"
        if ys.length == 3 then empty := empty+1
        if ys.length < n+3 then shorter := shorter+1
    IO.println s!"{j},{ps.length},{seen.length},{32*ps.length},{empty},{shorter}"

end Experiments.LWClassStudy
