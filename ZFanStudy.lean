import RCompress.Formats.Zstd.Joint.AdaptiveCapacity

open RCompress Zstd.Joined.Stored.Compact.Layout.Adaptive

def main : IO Unit := do
  IO.println "plan,lanes,indices,output_masks,counts,potential"
  let queries : List (List Nat) := [[],[0],[1],[2,1,3],[3,1,3],[7,12,0,9,8],
    (List.range 36).reverse.map (·+1),(List.range 36).map (fun i => (i*7)%11)]
  for (ps,id) in queries.zipIdx do
    let inputs := List.range 37
    let outputs := inputs.map (flags ps)
    let counts := inputs.map (score ps)
    let t := Tree.ask ps fun m =>
      if m.headD false then .ask [17,5] (fun xs => .done ((xs.count true)+4))
      else .done (m.count true)
    unless outputs.eraseDups.length == counts.eraseDups.length &&
        inputs.all (fun g => expand ps (score ps g) == flags ps g &&
          t.leaves.contains (t.run g)) do throw <| IO.userError "mask"
    IO.println s!"{id},{ps.length},{inputs.length},{outputs.eraseDups.length},{counts.eraseDups.length},{ps.length+1}"
