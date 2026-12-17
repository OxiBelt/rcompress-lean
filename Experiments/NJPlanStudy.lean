import RCompress.Formats.Zstd.Catalogue.Allocation.OptimalAllocation

namespace Experiments.NJPlanStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel RCompress.Zstd.Catalogue.Allocation

def run : IO Unit := do
  IO.println "shape,movable,slots,frames,baseline,selected,oracle,competitors"
  let ids := [13,256,65536]
  for shape in ["uniform","first","second","third","outside"] do
    let counts := match shape with
      | "first" => [13,2,1,3]
      | "second" => [1,13,2,3]
      | "third" => [2,1,13,3]
      | "outside" => [0,0,0,11]
      | _ => [4,4,4,4]
    let fs := ((ids++[99999]).zip counts).flatMap fun (i,w) =>
      List.replicate w (Frame.standard ⟨131072,i,none,false⟩ [] none)
    for m in [3:8] do
      let pool := [65536,2,256,0,65535,1,2^31].take m
      let f := solve fs ids pool
      let score := fieldCost f fs
      let mut best := fs.length*4
      let mut options := 0
      for a in pool do
        for b in pool do
          for c in pool do
            if a != b && b != c && c != a then
              let alt := fun i => if i == 13 then a else if i == 256 then b
                else if i == 65536 then c else i
              let cost := fieldCost alt fs
              best := min best cost
              options := options+1
      unless score == best && f 99999 == 99999 do throw <| IO.userError "assignment oracle"
      IO.println s!"{shape},{ids.length},{m},{fs.length},{fieldCost id fs},{score},{best},{options}"

end Experiments.NJPlanStudy
