import RCompress.Formats.Container.PlacementCursor

open RCompress RCompress.Container Placement Trade Builder

namespace OCursorStudy

def group (name : String) (ps : List Piece) : IO Unit := do
  let cs := rows ps
  let out := Trade.scan cs
  unless out == views cs && out.length == ps.length+1 do throw <| IO.userError "scans"
  let all := mass cs
  let mut peak := 0
  let mut good := 0
  for (v,i) in out.reverse.zipIdx do
    let s := Batch.gap ps i
    unless v == describe s && v.1.pos == s.pos && v.1.seen+v.2.future == all do
      throw <| IO.userError "alignment"
    if localGap v.1.last v.2.first then good := good+1
    peak := max peak (max v.1.seen v.2.future)
  unless peak == all do throw <| IO.userError "mass"
  IO.println s!"{name},{cs.length},{all},{out.length},{good},{2*cs.length},{cs.length*(cs.length+1)}"

end OCursorStudy

def main : IO Unit := do
  IO.println "workload,chunks,copied_header_bytes,cuts,adjacency_ok,scan_visits,split_visits"
  for (name,ps) in Batch.Gaps.groups do OCursorStudy.group name ps
  for n in [16,64,256] do
    for k in [0,1,3] do
      OCursorStudy.group s!"mix-{n}-{k}" (Batch.Grid.Trials.input n k)
