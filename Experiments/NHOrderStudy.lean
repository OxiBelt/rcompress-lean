import RCompress.Formats.Zstd.Catalogue.PermutationSafe

namespace Experiments.NHOrderStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue

def run : IO Unit := do
  IO.println "entries,rotations,orders,lookups,selected,diagnosticChanges"
  let c := Contract.mk 8388608 .inclusive .localUse (fun _ => none)
  for n in [0,1,2,3,4,7,8,16,32,64,128] do
    let ids := (List.range n).map (fun i => i*65537)
    let es := ids.map (fun id => Entry.mk id (.raw id (List.replicate 8 (id%251).toUInt8)))
    let .ok t := Catalogue.compile c es | throw <| IO.userError "initial book"
    let mut orders := 0
    let mut checks := 0
    let mut hits := 0
    for i in [0:n+1] do
      let entries := es.drop i ++ es.take i
      for other in [entries,entries.reverse] do
        let .ok u := Catalogue.compile c other | throw <| IO.userError "permutation"
        unless u.size == t.size do throw <| IO.userError "count"
        orders := orders+1
        for id in ids ++ [0,1,13,32768,2^31,2^32-1] do
          let pick := fun book => (chooseDictionary (installedPolicy c book) id).map
            (fun d => (d.id,d.content))
          unless pick t == pick u do throw <| IO.userError "order"
          checks := checks+1
          if (pick t).isSome then hits := hits+1
    let bad := [Entry.mk 1 (.raw 2 (List.replicate 8 0)),Entry.mk 3 (.formatted [])]
    let .error first := Catalogue.compile c bad | throw <| IO.userError "mismatch"
    let .error last := Catalogue.compile c bad.reverse | throw <| IO.userError "malformed"
    unless first != last do throw <| IO.userError "error precedence"
    IO.println s!"{n},{n+1},{orders},{checks},{hits},{first != last}"

end Experiments.NHOrderStudy
