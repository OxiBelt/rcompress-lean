import RCompress.Formats.Brotli.Reference.ShortIndices

open RCompress Brotli Brotli.Encode Brotli.Singleton

def main : IO Unit := do
  IO.println "distance,postfix,direct,symbol,extra,fee,aliases,oracle"
  for d in [1:49] do
    let c := if d ≤ 16 then Singleton.start else medium
    let p := params false c
    let i := if d ≤ 16 then recent d else numeric p d
    let mut count := 0
    let mut low := 100
    for t in configs do
      let q := params false t
      for k in [:q.afterDirect] do
        if q.resolve {} k 0 == d then
          count := count+1
          low := min low (field false t)
    unless p.resolve {} i.code i.extra == d && fee false c i == low &&
        low == (if d ≤ 16 then 6 else 8) do throw <| IO.userError "direct"
    IO.println s!"{d},{c.1.val},{p.direct},{i.code},{i.extra},{fee false c i},{count},{low}"
