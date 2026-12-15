import RCompress.Formats.Container.TileCutMinimum

open RCompress RCompress.Container Tiles

structure Case where
  bytes : Bytes
  machine : Packets.State

def sample (c : Convention) : IO (Array Case) := do
  let mut xs := #[]
  for i in List.range 9 do
    let head := (initial c []).take i
    let some x := Packets.consume c head | throw <| IO.userError "header"
    xs := xs.push ⟨head,x⟩
  for i in [0,1,2,3,4,6,7,9,15,42,74,99] do
    let ts := (decode i (count i-1)).reverse
    let head := initial c ts
    for missing in [[],[3],[3,2],[3,2,0]] do
      let before := head++missing
      let some z := Packets.consume c before | throw <| IO.userError "fragment"
      xs := xs.push ⟨before,z⟩
  return xs

def main : IO Unit := do
  IO.println "ordering_bit,length,pairs,pool,dead_separations"
  for c in [Convention.main,.ordering] do
    let points ← sample c
    let endings := ((points.map fun r => Cut.fill r.machine).toList.eraseDups).toArray
    let table := points.map fun x => endings.map fun tail => Aggregate.encode c (x.bytes++tail)
    let mut tally := Array.replicate 10 0
    let mut dead := Array.replicate 10 0
    for (x,i) in points.toList.zipIdx do
      let tail := Cut.fill x.machine
      unless (Aggregate.encode c (x.bytes++tail)).isSome &&
          (Aggregate.encode c ([0]++tail)).isNone do throw <| IO.userError "incomplete"
      dead := dead.modify tail.length (·+1)
      for (y,j) in points.toList.zipIdx do
        if i == j then continue
        let chosen := Cut.shortest x.machine y.machine
        let mut low := 10
        for k in [:endings.size] do
          if table[i]![k]! != table[j]![k]! then low := min low endings[k]!.length
        unless chosen.length == low && Aggregate.encode c (x.bytes++chosen) !=
            Aggregate.encode c (y.bytes++chosen) do throw <| IO.userError "minimal"
        tally := tally.modify low (·+1)
    for k in [0:10] do
      IO.println s!"{c == .ordering},{k},{tally[k]!},{endings.size},{dead[k]!}"
