import RCompress.Formats.Deflate.Learned.LearnedSharp

open RCompress Deflate Deflate.Learned Deflate.Learned.Skyline
def main : IO Unit := do
  IO.println "width,offers,required,fees,closest,most_expensive"
  for w in [1,2,3,4,5,6,8,9,16,17,32,64,128,256,512,1024,2048,4096,6145,8193,8194,16384,16385] do
    let ds := List.range' 1 (w-1) ++ [anchor]
    let offers := ds.filter fun d => decide (Live Extreme.book d)
    let prices := (Skyline.choices w).map (Skyline.fee Extreme.book)
    let req := Skyline.choices w
    let retained := Skyline.keep Extreme.book w offers.reverse
    let fees := retained.map (Skyline.fee Extreme.book)
    unless retained.length == slots w && prices.all fees.contains &&
        req.all (fun d => retained.any (fun e => decide (Beats Extreme.book w e d))) do
      throw <| IO.userError "forced"
    IO.println s!"{w},{offers.length},{req.length},{fees.length},{retained.min?.getD 0},{fees.max?.getD 0}"
