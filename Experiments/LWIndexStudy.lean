import RCompress.Formats.Shared.Search.ResidueDirectory

namespace Experiments.LWIndexStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

def run : IO Unit := do
  IO.println "ranks,stride,fields,writes,keys,queries,hits,mixed"
  for n in [0,1,7,128,255] do
    for stride in [1,2048] do
      let rs := ((List.range n).map fun i =>
        ((⟨i*stride%65536,Nat.mod_lt _ (by decide)⟩ : Parameter),i)).reverse
      let t := ranks rs
      let mut hit := 0
      let mut mixed := 0
      for i in [:67714] do
        let q : Mask.Code := ⟨i%67714,Nat.mod_lt _ (by decide)⟩
        let m := Mask.unpack q
        let direct := rs.filterMap fun (p,k) => if m.Allows p then some k else none
        unless t[q]? == direct.min? do throw <| IO.userError "minimum"
        if !direct.isEmpty then hit := hit+1
        if direct.length > 1 then mixed := mixed+1
      unless hit == t.size do throw <| IO.userError "key count"
      IO.println s!"{n},{stride},{(rs.map Prod.fst).eraseDups.length},{(postings rs).length},{t.size},67714,{hit},{mixed}"

end Experiments.LWIndexStudy
