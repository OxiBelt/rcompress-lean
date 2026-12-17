import RCompress.Formats.Zstd.Catalogue.Allocation.DisplacedSlot

namespace Experiments.NJMoveStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel RCompress.Zstd.Catalogue.Allocation

def run : IO Unit := do
  IO.println "offered,assignments,free,head,tail,changedSlots"
  for n in [3:17] do
    let pool := List.range n
    let mut used := 0
    let mut first := 0
    let mut spare := 0
    let mut changed := 0
    for a in pool do
      for b in pool do
        for c in pool do
          if a != b && b != c && a != c then
            let new := 0 :: [b,c].map (displace 0 a)
            unless new.eraseDups.length == 3 && new.all (pool.contains ·) do
              throw <| IO.userError "duplicate receiver"
            if a == 0 then first := first+1
            else if [b,c].contains 0 then used := used+1
            else spare := spare+1
            changed := changed+(([a,b,c].zip new).filter (fun p => p.1 != p.2)).length
    IO.println s!"{n},{used+first+spare},{spare},{first},{used},{changed}"

end Experiments.NJMoveStudy
