import RCompress.Formats.Container.PriceColumns

open RCompress RCompress.Container RCompress.Container.Placement
open RCompress.Container.Placement.Batch RCompress.Container.Placement.Batch.Grid

def main : IO Unit := do
  IO.println "chunks,padding_stride,stamps,marks,merge_tests,settle_tests,deferred,queries,total_tests,single_passes,limit"
  for n in [0,1,2,4,8,16,32,64,128,256] do
    for gap in [0,1,3,7] do
      let ps := Grid.Trials.input n gap
      let cs := Builder.rows ps
      let b := payload (expected cs)
      let events := orderedMarks cs
      let r := (catalog cs).length
      let ans := schedule cs b (n+1)
      let counts := traffic cs b (n+1)
      let mergeTests := work cs
      let total := mergeTests+counts.probes
      let cap := 33*r+n+1
      unless total ≤ cap && counts.deferred ≤ events.length && ans.length == n+1 do
        throw <| IO.userError "bound"
      let mut separate := 0
      for i in [0:n+1] do
        let split : Split := ⟨ps.take (n-i),ps.drop (n-i)⟩
        let t := split.template
        unless ans[i]? == some (Streams.candidate t) do throw <| IO.userError "value"
        separate := separate + Grid.Trials.charge t
      IO.println s!"{n},{gap},{r},{events.length},{mergeTests},{counts.probes},{counts.deferred},{n+1},{total},{separate},{cap}"
