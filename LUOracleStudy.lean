import RCompress.Formats.Brotli.Reference.ConfigurationOracle

open RCompress Brotli Brotli.Encode Brotli.Singleton

def main : IO Unit := do
  let boundaries := [16,48,112,536870992,536871000,67108860,2^32,2^62-16,2^62+534773744,wideMax] ++
    (List.range 25).map (fun k => 2^(k+5)+80) ++ (List.range 35).map (fun k => 2^(k+29)-16)
  let ds := (List.range' 1 48 ++ boundaries.flatMap (fun d => [d-1,d,d+1])).eraseDups
  IO.println "distance,ordinary,large,minima,price,aliases,optimal"
  for d in ds do
    if d > wideMax then continue
    let regular := Singleton.enumerate false d
    let large := Singleton.enumerate true d
    let costs := regular.map (fun (c,i) => 1+fee false c i) ++ large.map (fun (c,i) => 14+fee true c i)
    let best := Singleton.choose d
    let feasible := if best.window.large then large else regular
    unless costs.min? == some best.price && feasible.contains (best.config,best.index) do
      throw <| IO.userError s!"optimum {d}"
    IO.println s!"{d},{regular.length},{large.length},{costs.count best.price},{best.price},{costs.length},true"
