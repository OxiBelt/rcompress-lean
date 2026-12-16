import RCompress.Formats.Zstd.Huffman.Pairs.FourCertificate

open RCompress Zstd.Huffman.Pairs

def main : IO Unit := do
  IO.println "symbols,bytes,mandatory,interior,zero_interior_ok,changed_mark_reject"
  for n in [6,7,8,9,10,11,12,13,21,64,65,1023,1024,8192,131072] do
    let v := (parallelWire 0 ((List.range n).map (fun i => UInt8.ofNat (i%16)))).toArray
    let ids := required n
    let projected := ids.foldl (fun a i => a.modify i (fun _ => v[i]?.getD 0))
      (Array.replicate v.size (0 : UInt8))
    unless probeFour n projected do throw <| IO.userError "projection"
    let mut fails := 0
    for i in ids do
      let u := if i < 6 && v[i]? == some 0 then 1 else 0
      let trial := v.modify i (fun _ => u)
      unless !probeFour n trial && (decodeFour 0 n trial.toList).isNone do
        throw <| IO.userError "required"
      fails := fails+1
    IO.println s!"{n},{v.size},{ids.length},{v.size-ids.length},true,{fails}"
