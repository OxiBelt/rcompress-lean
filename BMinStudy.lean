import RCompress.Algorithms.GroupCombine
import RCompress.Cost.GroupProbe
import Std.Data.HashSet.Basic

open RCompress Brotli Resize Retention Common

namespace BMinStudy

def row (i : Nat) : IO Unit := do
  let d := Witness.dictionary
  let area := Witness.count
  let mut codes : Std.HashSet Nat := {}
  let mut queries := 0
  let mut accepted := 0
  for t in [:257] do
    let n := 2^56 + t*(area-1)/256
    let site : Site := ⟨size i+n,size i+d+1⟩
    let atom := Client.source i 62 d [site]
    let key := Common.encode (gather d [atom])
    unless (expand key).last == n && (Common.result d [atom]).toNat == n do
      throw <| IO.userError "maximum"
    codes := codes.insert key.toNat
    for c in [0,1,2^i-1,2^i,2^i+1,n-1,n,n+1,d] do
      let oracle := (List.range' 10 53).any fun j =>
        decide (address d (size i) site = address (d-c) (size j) site)
      let filter := Common.probe d c
      let merged := Common.combine key (Common.encode (gather d [filter]))
      let full := Common.encode (gather d [atom,filter])
      unless merged == full && ((expand merged).last == c) == oracle &&
          (expand key).admit c == oracle do throw <| IO.userError "probe"
      queries := queries+1
      if oracle then accepted := accepted+1
  unless codes.size == 257 do throw <| IO.userError "collision"
  IO.println s!"{i},{codes.size},{queries},{accepted}"

end BMinStudy

def main : IO Unit := do
  IO.println "exponent,keys,queries,accepted"
  for i in [10:56] do BMinStudy.row i
