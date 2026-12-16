import RCompress.Algorithms.Waves.ProbeNormal

open RCompress.LZ.Wave.Joint.Probe Oracle Normal

def main : IO Unit := do
  IO.println "n,trees,forms,header_forms,ordering_forms,strict"
  for n in [:4] do
    let ts := library n
    let normal := (ts.map form).eraseDups
    let mut strict := 0
    for t in ts do
      let f := form t
      if let .fees order := f then
        unless (edges n).all order.contains && order.length == n do
          throw <| IO.userError "permutation"
      if (Oracle.all n).any (fun x => (f.tree.path x).length < (t.path x).length) then
        strict := strict+1
    let h := normal.countP (fun z => z == .header)
    IO.println s!"{n},{ts.length},{normal.length},{h},{normal.length-h},{strict}"
