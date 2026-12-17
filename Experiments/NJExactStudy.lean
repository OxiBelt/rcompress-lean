import RCompress.Formats.Zstd.Catalogue.Allocation.AssignmentOracle

namespace Experiments.NJExactStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel RCompress.Zstd.Catalogue.Allocation

def run : IO Unit := do
  IO.println "movable,offered,implicit,vectors,legal,minimum,winners,selected"
  for n in [0:6] do
    let ids := (List.range n).map (· + 70000)
    let req := ids.flatMap (fun id => List.replicate (id%7+1) id)
    for locked in [false,true] do
      let stream := (if locked then [0] else []) ++ req
      let fs := stream.map (fun i => Frame.standard ⟨131072,i,none,false⟩ [] none)
      for m in [0:7] do
        let pool := [65536,0,2^31,1,256,2].take m
        let rows := candidates fs ids pool
        let slots := usable fs ids pool
        let mut low := 4*fs.length+1
        let mut ties := 0
        for row in rows do
          let price := fieldCost (pairUp ids row) fs
          if price < low then
            low := price
            ties := 1
          else if price == low then ties := ties+1
        let feasible := decide (n ≤ slots.length)
        let f := allocate fs ids pool
        unless (!rows.isEmpty) == feasible && (vectors pool n).length == m^n do
          throw <| IO.userError "oracle domain"
        if feasible then
          unless low == fieldCost f fs && rows.contains (ids.map f) do throw <| IO.userError "optimum"
        let best := if feasible then toString low else "none"
        let choice := if feasible then toString (fieldCost f fs) else "none"
        IO.println s!"{n},{m},{locked},{m^n},{rows.length},{best},{ties},{choice}"

end Experiments.NJExactStudy
