import RCompress.Formats.Container.TileAnchored

open RCompress RCompress.Container Tiles Tiles.Aggregate Anchors

def main : IO Unit := do
  let mut probes := []
  for n in [0:104] do
    let total := Tiles.count n
    let k := min 17 total
    for j in [0:k] do
      let id := (total-1)*j/(k-1)
      let v := BitVec.ofNat 65 (offset n+id)
      let expected := Snapshot.load n id
      probes := (v,expected)::probes
  for n in [offset 104,offset 104+1,2^65-1] do
    probes := (BitVec.ofNat 65 n,none)::probes
  IO.println "backward,forward,budget,windows,seed_advances,probes,queries,cold_steps,forward_steps,backward_steps,weighted,peak"
  for p in [Tariff.mk 1 1 (by decide) (by decide),⟨2,1,by decide,by decide⟩,
      ⟨1,3,by decide,by decide⟩,⟨4,7,by decide,by decide⟩] do
    let mut prev := 101
    for t in [0:800] do
      let b := t/p.backward
      let f := t/p.forward
      let size := fee p t
      if size == prev then continue
      prev := size
      let data := materialize b f
      let read := Lookup.probe (lookup b f data)
      let mut next := 0
      let mut backSteps := 0
      let mut peak := 0
      let mut cold := 0
      let mut calls := 0
      unless data.size == size do throw <| IO.userError "materialize"
      for j in targets do
        unless lookup b f data j == Register.seed j do throw <| IO.userError "window"
      for (v,answer) in probes do
        unless read v == answer do throw <| IO.userError "decode"
        if v.toNat ≥ 4 && answer.isSome then
          let j := Predict.start v.toNat
          let a := address b f (entry b f j)
          next := next + (j-a)
          backSteps := backSteps + (a-j)
          peak := max peak (delay p a j)
          cold := cold+j
          calls := calls+1
      unless peak ≤ t do throw <| IO.userError "peak"
      let weighted := next*p.forward + backSteps*p.backward
      IO.println s!"{p.backward},{p.forward},{t},{size},{(table b f).sum},{probes.length},{calls},{cold},{next},{backSteps},{weighted},{peak}"
      if size == 1 then break
