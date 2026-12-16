import RCompress.Formats.Zstd.Joint.PhysicalOracle

open RCompress LZ LZ.Wave Zstd Zstd.Joined Stored

namespace ZOracleStudy

def binary (n m : Nat) : Bytes :=
  (List.range n).map (fun j => UInt8.ofNat ((m / 2^j)%2))

end ZOracleStudy

def main : IO Unit := do
  IO.println "length,width,inputs,products,distinct_prices,frontier,lost_by_bit_front"
  for n in [:8] do
    for w in [2,4,8] do
      let mut paths := 0
      let mut different := 0
      let mut answers := 0
      let mut lost := 0
      for i in [:2^n] do
        let v := ZOracleStudy.binary n i
        let r := Joined.Request.full v 7 w
        let raw := Stored.Product.all r
        let optimum := Joint.Oracle.pareto raw
        let selected := (Stored.solve r).map view
        let earlier := r.solve.map (fun x => ((body x.tokens).length,x.price.2))
        unless selected.length == optimum.length && optimum.all selected.contains &&
            !selected.isEmpty do throw <| IO.userError "product"
        paths := paths+raw.length
        different := different+raw.eraseDups.length
        answers := answers+optimum.length
        if !(optimum.all earlier.contains) then lost := lost+1
      IO.println s!"{n},{w},{2^n},{paths},{different},{answers},{lost}"
