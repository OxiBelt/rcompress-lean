import RCompress.Formats.Brotli.Scalars.SignatureIndex

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "workload,all,words,probes,keyHits,encodable,keys,bytes"
  let bank := (List.range 128).map fun i => (List.range 12).map fun j =>
    UInt8.ofNat (65+(i+j*7)%26)
  let wide := (List.range 128).map fun i =>
    [UInt8.ofNat (240+i%8),UInt8.ofNat i,97,98,192,194,97,98,255,0,0,90]
  for (words,id) in [bank,wide,bank.map (fun x => wire true 1 x)].zipIdx do
    for mode in [false,true] do
      let prepared := words.map (prepare mode)
      let mut hit := 0
      let mut aliases := 0
      for dst in prepared do
        for src in prepared do
          if src.key == dst.key then hit := hit+1
          if (src.find dst).isSome then aliases := aliases+1
      let bytes := (prepared.map fun s => s.key.length).sum
      unless bytes == words.flatten.length && aliases ≥ words.length && aliases ≤ hit do
        throw <| IO.userError "index"
      let keys := (prepared.map Summary.key).eraseDups.length
      IO.println s!"{id},{mode},{words.length},{words.length^2},{hit},{aliases},{keys},{bytes}"
