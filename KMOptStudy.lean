import RCompress.Formats.Zstd.Huffman.Alternating.QuoteCorrect

open RCompress Zstd Zstd.FSE Zstd.Huffman Zstd.Huffman.Alternating

def main : IO Unit := do
  IO.println "log,first,second,symbols,supported,decoded,min,max"
  for log in [5,6] do
    let m := 2^log
    let choices := [[1,(m:Int)-1],[-1,(m:Int)-1],[(m:Int)-1,1],[(m:Int)-1,-1],
      [(m:Int)-3,1,2],[1,0,(m:Int)-1],[-1,0,(m:Int)-1]]
    for ps in choices do
      let d : Description := ⟨log,ps⟩
      let mut lowPrice := 129
      let mut largest := 0
      let mut count := 0
      let mut supported := 0
      for v in [:64] do
        let ws := (List.range 6).map (fun i => if v.testBit i then ps.length-1 else 0)
        if Eligible d ws then supported := supported+1
        let q := quote d ws
        let enc := render d ws
        unless q == enc.map List.length do throw <| IO.userError "price"
        if let some bytes := enc then
          unless readWeights bytes == some (ws,[]) do throw <| IO.userError "read"
          lowPrice := min lowPrice bytes.length
          largest := max largest bytes.length
          count := count+1
      IO.println s!"{log},{ps[0]!},{ps[1]!},{ps.length},{supported},{count},{lowPrice},{largest}"
