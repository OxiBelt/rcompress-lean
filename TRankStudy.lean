import RCompress.Formats.Container.TileRank

open RCompress RCompress.Container Tiles

def main : IO Unit := do
  IO.println "suffix,tests,cuts,bits,extent64,fits_counter_window"
  for n in List.range 16 ++ [32,64,96,100,101,102,103,104,105,128,512,1024,4096] do
    let k := (roll base n).here
    let samples := min k 65
    let mut tested := 0
    unless (Snapshot.load n k).isNone do throw <| IO.userError "hole"
    for i in [0:samples] do
      let value := i*(k-1)/(samples-1)
      let some xs := Snapshot.load n value | throw <| IO.userError "valid"
      let q := Snapshot.save xs
      unless span xs == n && q.size == n && q.id == value &&
          q.counts == roll base n do throw <| IO.userError "stream"
      if n < 129 then
        unless q.id == rank xs.reverse && Snapshot.restore n value == some xs do
          throw <| IO.userError "independent numbering"
      let cuts := if n < 32 then List.range (xs.length+1) else
        [0,1,xs.length/3,xs.length/2,xs.length-1,xs.length].eraseDups
      for j in cuts do
        let v := Snapshot.save (xs.take j)
        unless (xs.drop j).foldl Snapshot.push (Snapshot.thaw v.size v.id) == q do
          throw <| IO.userError "restore"
        tested := tested+1
    let bits := if k == 1 then 0 else (k-1).log2+1
    IO.println s!"{n},{samples},{tested},{bits},{decide (k ≤ 2^64)},{decide ((roll base n).three < 2^64)}"
