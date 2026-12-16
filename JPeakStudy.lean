import RCompress.Formats.Deflate.Learned.DistanceMaximum

open RCompress LZ Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "seed,active,distinct,used_slots,unoccupied,missing"
  for seed in [:24] do
    let xs := (List.range (seed*17)).map fun j =>
      Token.copy (1+(48271*j+seed*7)%32768) 5
    let b := Training.train xs
    let ys := Learned.alphabet b
    let hits := ys.map (Learned.index (hole b))
    unless ys.length ≤ 27 && hits.eraseDups.length == ys.length &&
        ys.all (rates b).contains && (rates b).all ys.contains do throw <| IO.userError "cap"
    IO.println s!"{seed},{(rates b).length},{ys.length},{hits.length},{27-hits.length},{hole b}"
