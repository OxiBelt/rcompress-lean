import RCompress.Formats.Container.BodyPeak

open RCompress RCompress.Container RCompress.Container.Stream Wire
namespace KBodyStudy

def inputs (n mode : Nat) : List Piece :=
  (List.range n).flatMap fun i =>
    let len := if mode == 1 then (12*i+3)%123 else i%3
    let x := Store.piece (List.replicate len (UInt8.ofNat i))
    if mode == 2 then [.padding (i*3),x] else [x]

def run (n mode : Nat) : IO Unit := do
  let ps := inputs n mode
  let mut admitted := 0
  let mut steps := 0
  let mut bodyCuts := 0
  let mut largest := 0
  let mut strict := 0
  for i in [:ps.length+1] do
    let s := Placement.Batch.gap ps i
    let some raw := s.emit {} | continue
    let some f := Frame.parse raw | throw <| IO.userError "frame"
    let mut z := LayoutState.start {} f.flags
    for a in f.entries do
      let some y := LayoutState.attempt {} z a | throw <| IO.userError "layout"
      let c := a.chunk
      let body := c.value.put
      let old := z.pending.volume
      let next := y.pending.volume
      let live := Occupancy.before Route.reader Pressure.active (.initial a.offset z.pending) body
      let predicted := Pressure.localPeak old next c
      unless body.length == c.payloadSize && max old (max live next) == predicted do
        throw <| IO.userError "local estimate"
      if next > max old live then strict := strict+1
      largest := max largest predicted
      steps := steps+1
      bodyCuts := bodyCuts+body.length
      z := y
    admitted := admitted+1
  unless admitted > 0 do throw <| IO.userError "no cut"
  IO.println s!"{n},{mode},{ps.length+1},{admitted},{steps},{bodyCuts},{strict},{largest}"

end KBodyStudy

def main : IO Unit := do
  IO.println "rows,mode,gaps,placed,chunks,body_bytes,last_strict,maximum"
  for n in [1,2,8,16,32] do
    for mode in [:3] do KBodyStudy.run n mode
