import RCompress.Formats.Zstd.Catalogue.Allocation.FieldAccounting

namespace Experiments.NJCostStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel RCompress.Zstd.Catalogue.Allocation

def run : IO Unit := do
  IO.println "frames,mutableIDs,requests,skips,subtotal,fixed,total"
  let ids := [0,1,13,256,65536,2^31]
  for n in [0,1,2,4,8,16,32,64,128,256,1024] do
    let frames := (List.range n).map fun j =>
      let h := Header.mk 131072 (ids[j%6]?.getD 0) none false
      if j%7 == 0 then Frame.skip 0x184d2a50 [] else .standard h [] none
    for i in [0:ids.length+1] do
      let active := ids.drop i
      let f := pairUp active active.reverse
      let chargeAt := fun id => Relabel.charge (f id)
      let subtotal := weighted chargeAt (frequency frames) active
      let fixed := outside active (requests frames) chargeAt
      let total := fieldCost f frames
      unless subtotal+fixed == total do throw <| IO.userError "fixed terms"
      IO.println s!"{n},{active.length},{(requests frames).length},{n-(requests frames).length},{subtotal},{fixed},{total}"

end Experiments.NJCostStudy
