import RCompress.Formats.Zstd.Joint.OrderedContext

open RCompress Zstd.Joined Stored Compact Box Compact.Context

def filterWork (credit : Int) (i : Nat) (t : Table) : List Peak → Nat
  | [] => 0
  | l::ls =>
    let visit := t.cs.length+t.ps.length
    let ok := Compact.Context.project i {t with ls := [l]} credit
    if ok then visit+filterWork credit i t ls else visit

def main : IO Unit := do
  IO.println "horizon,full,short_circuit,ordered,insertions,tests,visits,max_sort,max_visits,strict"
  for i in [0,4,8,16,32,64,256,4096,65536,131072] do
    let mut full := 0
    let mut direct := 0
    let mut scans := 0
    let mut cost := 0
    let mut checks := 0
    let mut largest := 0
    let mut biggest := 0
    let mut strict := 0
    let data := [(0,1,0),(1,2,1),(2,125,15),(31,126,16),(32,127,21),
      (128,128,63),(4095,30000,65535),(4096,32511,128)]
    let rows := data.map fun (l,c,p) =>
      (⟨⟨i,.pending 0 1 p (c == 1),classify false i l c⟩,[],0⟩ : Box.Ledger)
    for x in rows do
      for y in rows do
        for credit in ([-8,0,8,64] : List Int) do
          let t := Compact.Context.cache false i x y
          let (decision,steps) := Sweep.check i t credit
          let front := t.ls.length*t.cs.length
          let setup := Sweep.sorting (Sweep.limits i t)
          let original := (Compact.Context.bill i t).tests
          let current := filterWork credit i t t.ls
          direct := direct+current
          unless current ≤ original && decision == Compact.Context.project i t credit &&
              decision == control i t credit && front ≤ 15 && setup ≤ 10 &&
              steps ≤ 78 do throw <| IO.userError "sweep"
          largest := max largest setup
          biggest := max biggest steps
          full := full+original
          scans := scans+steps
          cost := cost+setup
          checks := checks+front
          if steps+front+setup < current then strict := strict+1
    IO.println s!"{i},{full},{direct},{cost+scans+checks},{cost},{checks},{scans},{largest},{biggest},{strict}"
