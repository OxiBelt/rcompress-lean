import RCompress.Formats.Zstd.Huffman.Reduction.PriceSweep

open RCompress Zstd Huffman Alternating Reduction

def hex (data : Bytes) :=
  let ds := "0123456789abcdef".toList.toArray
  String.ofList (data.flatMap fun x => [ds[x.toNat/16]?.getD '?',ds[x.toNat%16]?.getD '?'])

def main : IO Unit := do
  IO.println "origin,baseline,optimum,improvement,slots,log,first,second,rare_tail,wire"
  let base := (ledger (menu 2)).toArray
  unless winners.size == 241 do throw <| IO.userError "array"
  for a in List.finRange 241 do
    let some (_,n) := base[a.val]?.getD none | throw <| IO.userError "menu"
    let some (p,m) := decision a | throw <| IO.userError "absent"
    let v := Reduction.header a
    let some (b,r) := readBook (v++[37,44]) | throw <| IO.userError "parse"
    unless b.widths == Pairs.widths a && b.depth == 4 && r == [37,44] &&
        m ≤ n && m == v.length && m == Reduction.price a do throw <| IO.userError "result"
    let .normalized d := p | throw <| IO.userError "direct"
    let w := d.weights
    IO.println s!"{a.val},{n},{m},{n-m},{w.length},{d.log},{w[0]!},{w[1]!},{count (w.drop 2)},{hex v}"
