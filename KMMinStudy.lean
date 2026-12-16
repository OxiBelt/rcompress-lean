import RCompress.Formats.Zstd.Huffman.Pairs.FlatWindow
import RCompress.Formats.Zstd.Huffman.Alternating.DuoMinimum

open RCompress Wire Zstd Zstd.FSE Zstd.Huffman

def replay (t : Table) (pre : List Nat) (i j extra : Nat) : Option (Nat × Nat × Bits) :=
  pre.reverse.foldlM (fun (a,b,bs) x => do
    let (k,z) ← t.linear x b
    return (k,a,z++bs)) (i,j,List.replicate extra true)

def textBytes (xs : Bytes) := String.intercalate "-" (xs.map (fun x => toString x.toNat))

def main : IO Unit := do
  IO.println "origin,mass0,trials,minimum,maximum,first,longest"
  for origin in ([1,11,17,48,97,113,114,240] : List Pairs.Origin) do
    let ws := Pairs.weights origin
    let pre := ws.take (ws.length-2)
    for m in [25:32] do
      let t := build 5 [Int.ofNat m,Int.ofNat (32-m)]
      let some first := writeDuo t ws | throw <| IO.userError "canonical"
      let mut trials := 0
      let mut longest := first
      for i in t.source 1 do
        let w := t.cells[i]!.interval.width
        if w == 0 then continue
        for j in t.source 1 do
          let some (a,b,bs) := replay t pre i j (w-1) | throw <| IO.userError "path"
          let v := Reverse.finish (high 5 a++high 5 b++bs)
          unless readDuo t v == some ws && first.length ≤ v.length && v.length ≤ first.length+1 do
            throw <| IO.userError "price"
          if v.length > longest.length then longest := v
          trials := trials+1
      IO.println s!"{origin.val},{m},{trials},{first.length},{longest.length},{textBytes first},{textBytes longest}"
