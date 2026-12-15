import RCompress.Algorithms.Waves.DirectPaths

open RCompress LZ LZ.Wave Joint

namespace PPathsStudy

def test (id : Nat) (v : Bytes) (slots : Nat) : IO Unit := do
  let h := "ababa".toUTF8.data.toList
  let p : Limits := ⟨16,3,258⟩
  let all := LZ.enumerate p h v
  let mut prior := []
  for depth in [0,1,2,3,4,6,8,16] do
    let graph := Graph.indexed p (h++v).toArray slots depth
    let found := paths graph h.length
    unless prior.all found.contains && found.all (fun ts => LZ.decode p h ts == some v) &&
        (depth != 16 || all == found) do throw <| IO.userError "domain"
    let suffixes := (List.range (v.length+1)).map (fun j => paths graph (h.length+j))
    unless suffixes.all (fun xs => !xs.isEmpty) do throw <| IO.userError "suffix"
    let total := (suffixes.map List.length).sum
    IO.println s!"{id},{slots},{depth},{all.length},{found.length},{total}"
    prior := found

end PPathsStudy

def main : IO Unit := do
  IO.println "case,slots,depth,all_parses,graph_parses,suffix_parses"
  for (s,id) in (["","b","ababab","aaaaaaaa","abababb","aababa","bacabad","bbbbabba"] : List String).zipIdx do
    for slots in [1,7,16,64] do PPathsStudy.test id s.toUTF8.data.toList slots
