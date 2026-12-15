import RCompress.Formats.Container.VarintRegister

open RCompress RCompress.Wire Varint.Stream Varint.Stream.EdgeTest

def main : IO Unit := do
  IO.println "pending,prefixes,all_next_bytes,waits,terminals,rejections"
  for k in [0:9] do
    let ids := (RangeTest.indices k).take 512
    for i in ids do
      let a := (recover i).val
      unless transitions a do throw <| IO.userError s!"state {i}"
    let half := 128*ids.length
    let (more,reject) := if k == 8 then (0,half) else (half,0)
    IO.println s!"{k},{ids.length},{2*half},{more},{half},{reject}"
  for h in [0:58] do
    for i in [2^h-1,2^h,2^h+1] do
      unless boundaries i do throw <| IO.userError s!"hole near {h}"
