import RCompress.Formats.Zstd.Joint.PendingBands

open RCompress Zstd Zstd.Joined Pending.Bands Wire

def main : IO Unit := do
  IO.println "pending,points,segments,biggest_segment,changes,off_table"
  for n in [0,1,15,23,64,65535,131071,131078] do
    let x := Late.pending 0 0 n false
    let mut longest := 0
    let mut segments := 0
    let mut changes := 0
    let mut outside := 0
    let mut v := x.resolve 0
    for p in [:131074] do
      let q := lower p x
      let table := Zstd.Seq.litBands
      let k := table.takeWhile (fun b => b.last < n+p)
      let startAt := match k.getLast? with
        | some b => b.last + 1 - n
        | none => 0
      if k.length = table.length then outside := outside + 1
      unless startAt == q && q ≤ p && (q == 0 || (cutSet x).contains q) &&
          Band.find (n+p) table == Band.find (n+q) table do throw <| IO.userError "bound"
      let y := x.resolve p
      if q = p then
        segments := segments+1
        if v != y then changes := changes+1
        v := y
      unless y == v do throw <| IO.userError "changed"
      longest := max longest (p+1-q)
    IO.println s!"{n},131074,{segments},{longest},{changes},{outside}"
