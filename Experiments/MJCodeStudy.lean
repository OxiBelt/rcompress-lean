import RCompress.Formats.Brotli.Snapshots.MaskRank

namespace Experiments.MJCodeStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Ordinal

def run : IO Unit := do
  let a := ((List.range 7).map Snapshots.counts).toArray
  let t : Table := fun n => Snapshots.read (a[n]?.getD #[])
  IO.println "length,state,words,distinct,largest,reused"
  for n in [:7] do
    let xs := (List.range (5^n)).map fun c =>
      (List.range n).map fun i => ([65,192,224,240,248] : Bytes)[(c/5^i)%5]?.getD 0
    for i in [:12] do
      let q := Snapshots.state i
      let book := language n q
      let mut high := 0
      let mut keys : Std.HashSet Nat := ∅
      for word in xs do
        let h := rank t q word
        let p := Snapshots.observe q word
        unless h == book.idxOf p && h < book.length do throw <| IO.userError "rank"
        high := max high h
        keys := keys.insert h
      unless keys.size == book.length do throw <| IO.userError "omitted"
      IO.println s!"{n},{i},{xs.length},{keys.size},{high},{xs.length-keys.size}"

end Experiments.MJCodeStudy
