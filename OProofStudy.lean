import RCompress.Formats.Container.DirectoryCredit

open RCompress RCompress.Container
open RCompress.Container.Stream.Debt RCompress.Container.Stream.Debt.Trials
open RCompress.Container.Stream.Debt.Queue

def main : IO Unit := do
  IO.println "resources,prior,peak_rows,peak_header_bytes,row_comparisons,byte_pairs,corrupt,early,latest_detected"
  for n in [1,2,4,8,16,24,32] do
    let ps := pieces n
    for k in [0:n+1] do
      let d := makeDir ps k 12
      let cs := entries (withDir ps k d)
      let (rc,rp,_) := probe rows cs
      let (bc,bp,_) := probe bytes cs
      unless check rows cs && check bytes cs && rp == max k (n-k) && rc == n &&
          bc == (d.entries.map bytes).sum do throw <| IO.userError "match"
      let mut bad := 0
      let mut early := 0
      let mut latest := 0
      for v in variations d do
        let test := entries (withDir ps k v)
        unless check rows test && check bytes test do throw <| IO.userError "credit"
        let (_,_,first) := probe rows test
        if first != 0 then
          latest := max latest first
          if first < test.length then early := early+1
        bad := bad+1
      IO.println s!"{n},{k},{rp},{bp},{rc},{bc},{bad},{early},{latest}"
