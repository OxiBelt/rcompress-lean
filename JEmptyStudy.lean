import RCompress.Formats.Deflate.Learned.LearnedEmpty

open RCompress LZ Deflate Deflate.Learned

def main : IO Unit := do
  let b := trained [.lit 0]
  IO.println "size,tail,expanded,avoided,prices"
  for n in [0,1,3,17,257,258,259,516,775] do
    for tail in [0,3,258,n] do
      let v := List.replicate (n-tail) 1 ++ List.replicate (min tail n) 0
      let r : Learned.Request := ⟨[0,0,1],v,3,0,4,16⟩
      let result := Quote.check b .widths r
      let count := result.2
      let full := Quote.masked b .widths r
      unless result.1 == full && count == min n (tail+258) &&
          (full.isEmpty == decide (tail < n)) do throw <| IO.userError "stop"
      IO.println s!"{n},{tail},{count},{n-count},{full.length}"
