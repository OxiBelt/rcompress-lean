import RCompress.Formats.Shared.Compile
import RCompress.Formats.Shared.Search.ClassPartition

namespace Experiments.LWBankStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

def sample (n modulus : Nat) : Array Transform :=
  (List.range n).toArray.map fun i =>
    ⟨[UInt8.ofNat (i%modulus)],.all (.shift (i*8191%65536)),[97,98]⟩

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "builtin"
  IO.println "family,recipes,classes,biggest,checks"
  for (ts,id) in ([#[],s.transforms] ++ [1,2,3,7,16,31,127,255].map
      (sample 255)).zipIdx do
    let work := jobs ts
    let mut peak := 0
    let mut ranks : Array Nat := #[]
    for j in work do
      peak := max peak j.rows.length
      for (p,r) in j.rows do
        unless ts[r]? == some (j.shape.atParam p) do throw <| IO.userError "row"
        ranks := ranks.push r
    unless rowCount work == ts.size && ranks.qsort (· < ·) == (List.range ts.size).toArray do
      throw <| IO.userError "rank partition"
    IO.println s!"{id},{ts.size},{work.length},{peak},{ranks.size}"

end Experiments.LWBankStudy
