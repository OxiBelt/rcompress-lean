import RCompress.Formats.Zstd.Joint.PackingStudies

open RCompress LZ Wave Zstd Zstd.Joined Stored Compact Layout

namespace ZColumnRowsStudy

def label : Plane → String
  | .a => "a"
  | .b => "b"
  | .c => "c"
  | .d => "d"
  | .e => "e"

def test (v : Bytes) (id stride : Nat) : IO Unit := do
  let r : Joined.Request := ⟨v,13,3,4,24⟩
  let n := v.length
  let tab := (Compact.selector r).build (n+1) (n+1)
  let mut jobs : List Plane.Job := []
  let mut line := 0
  let mut items := 0
  let mut scanned := 0
  let data := table stride
  for i in [:n+1] do
    let labels := tab.read [] (i+1)
    let xs := (labels.map (·.code.state)).toArray
    let words := Layout.keys stride xs
    let stripes := columns words
    let flatBytes := Layout.rows words
    let ids := List.range xs.size
    items := items+xs.size
    line := line+stripes.size
    for j in [:xs.size] do
      let some b := words[j]? | throw <| IO.userError "missing"
      let back := scalar stride 6 data i b
      unless some back == xs[j]? && readRow flatBytes j == some b &&
          stripes.read j == some b do throw <| IO.userError "key"
      if j == 0 || j == xs.size/2 || j+1 == xs.size then
        let target := ids.filter (fun k => xs[k]? == some back)
        unless Layout.find stride Plane.all xs back == target &&
            Layout.find stride Plane.all.reverse xs back == target do
          throw <| IO.userError "search"
        jobs := ⟨stripes,Octets.split b,ids⟩::jobs
        scanned := scanned+ids.length
  unless line == 5*items do throw <| IO.userError "layout"
  for w in [4,16] do
    let score := Plane.costs w jobs
    let frontier := Plane.frontier jobs (fun z => z) (Plane.compact w)
    let base := score Plane.all
    let price := Plane.menu.map score
    unless price.all (fun p => frontier.any (fun xs => (score xs).1 ≤ p.1 && (score xs).2 ≤ p.2)) do
      throw <| IO.userError "incomplete"
    for ps in frontier do
      let (x,y) := score ps
      let name := String.join (ps.map label)
      IO.println s!"{id},{stride},{w},{items},{line},{jobs.length},{scanned},{base.1},{base.2},{name},{x},{y}"

end ZColumnRowsStudy

def main : IO Unit := do
  IO.println "case,stride,width,keys,bytes,queries,candidates,default_reads,default_batches,order,reads,batches"
  let cases : List Bytes := [List.replicate 12 0,(List.range 15).map (fun k => UInt8.ofNat (k%4)),
    (List.range 20).map (fun i => UInt8.ofNat ((i*i+i/7)%2))]
  for (v,id) in cases.zipIdx do
    for w in [128,133] do ZColumnRowsStudy.test v id w
