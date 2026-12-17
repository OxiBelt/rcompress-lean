import RCompress.Formats.Zstd.Dict.DictEnvelope
import RCompress.Formats.Zstd.Catalogue.Relabel.DefaultChoice
import RCompress.Formats.Zstd.Catalogue.Relabel.RenamedCost

namespace Experiments.NIMinStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel

def run : IO Unit := do
  IO.println "pattern,frames,plans,pairs,oldBytes,bestBytes,worstBytes,optimalPlans"
  let slots := [0,1,256,65536]
  let ids := [13,32768,65536,2^31]
  let c := Contract.mk httpMax .inclusive .localUse (fun _ => none)
  let make := fun id => Entry.mk id (.raw id (List.replicate 8 (id%251).toUInt8))
  let .ok a := provision c (ids.map make) | throw <| IO.userError "send"
  for (name,counts) in [("uniform",[2,2,2,2]),("early",[9,4,2,1]),
      ("late",[1,2,4,9]),("tied",[7,2,2,7]),("single",[0,1,0,0])] do
    let files := (ids.zip counts).flatMap fun (i,n) =>
      let d := Descriptor.mk 3 true true false 0
      let h := RawHeader.mk d 56 i 0
      let xs := [i.toUInt8]
      let wire := h.bytes ++ (selectBlock true xs).bytes ++ Dict.suffix true xs
      List.replicate n wire
    let wire := files.flatten
    let some fs := readSeries files.length wire | throw <| IO.userError "wire"
    let mut prices := []
    let mut best := wire.length
    let mut worst := 0
    for u in slots do
      for v in slots do
        for w in slots do
          for x in slots do
            let picks := [u,v,w,x]
            if picks.eraseDups.length == 4 then
              let route := fun i => picks[ids.idxOf i]?.getD 0
              let entries := ids.map (fun i => Relabel.assign (route i) (make i).src)
              let .ok b := provision c entries | throw <| IO.userError "receive"
              let some ys := Relabel.rewrite a.settings b.settings route wire
                | throw <| IO.userError "transfer"
              prices := (ys.length,fieldCost route fs)::prices
              best := min best ys.length
              worst := max worst ys.length
    let mut optimal := 0
    for (n,t) in prices do
      if n == best then optimal := optimal+1
      for (m,u) in prices do
        unless n+u == m+t do throw <| IO.userError "cross identity"
    IO.println s!"{name},{files.length},{prices.length},{prices.length^2},{wire.length},{best},{worst},{optimal}"

end Experiments.NIMinStudy
