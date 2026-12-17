import RCompress.Formats.Zstd.Catalogue.Allocation.OfferOrder

namespace Experiments.NJOrderStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel RCompress.Zstd.Catalogue.Allocation

def run : IO Unit := do
  IO.println "sources,shape,hotCount,slotCount,zero,one,two,four"
  for n in [0,1,3,4,8,16,64,128,256,512,1024,4096] do
    let ids := List.range n
    let offers := ids.map fun i => if i%4 == 0 then i else if i%4 == 1 then 65536+i
      else if i%4 == 2 then 256+i else 2^31+i
    for mode in ["uniform","rising","periodic","heavy"] do
      let freq := fun i => match mode with
        | "uniform" => 1
        | "rising" => i
        | "periodic" => i%17
        | _ => if i == n/2 then n*100 else 0
      let sorted := prioritize freq ids
      let slots := cheapest offers
      let widths := slots.map Relabel.charge
      unless sorted.length == n && slots.length == n &&
          (sorted.zip sorted.tail).all (fun pair => freq pair.2 ≤ freq pair.1) &&
          (widths.zip widths.tail).all (fun pair => pair.1 ≤ pair.2) do
        throw <| IO.userError "objective order"
      IO.println s!"{n},{mode},{(sorted.head?.map freq).getD 0},{slots.length},{widths.count 0},{widths.count 1},{widths.count 2},{widths.count 4}"

end Experiments.NJOrderStudy
