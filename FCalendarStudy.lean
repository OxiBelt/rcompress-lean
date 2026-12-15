import RCompress.Formats.Deflate.JointEdgeScan

open RCompress LZ LZ.Wave Joint Deflate Deflate.JointFixed

namespace FCalendarStudy

def test (id : Nat) (v : Bytes) (depth : Nat) : IO Unit := do
  let a := Graph.indexed limits v.toArray 17 depth
  let mut links := 0
  let mut cells := 0
  let mut peak := 0
  let mut longest := 0
  let mut expanded := 0
  for i in [:v.length] do
    let ss := a.candidates i
    let top := Ring.peak Span.hi ss
    let q := Calendar.build top ss
    unless Calendar.count q (top+1) == ss.length && q.size == top+1 do
      throw <| IO.userError "size"
    for k in [:top+1] do
      let ds := Calendar.read q k
      let simple := (ss.filter (fun s => k == s.hi)).map Span.distance
      unless ds == simple do throw <| IO.userError "buckets"
      peak := max peak ds.length
    longest := max longest top
    cells := cells+q.size
    links := links+ss.length
    expanded := expanded+((ss.flatMap Span.tokens).length)
  IO.println s!"{id},{depth},{v.length},{links},{cells},{peak},{longest},{expanded}"

end FCalendarStudy

def main : IO Unit := do
  IO.println "case,depth,positions,slots_filled,allocated_cells,peak_list,maximum,expanded_copies"
  let data : List Bytes := [[],[0,1,0,1,0,1],List.replicate 260 3,
    (List.range 144).map (fun n => UInt8.ofNat (n%13)),
    (List.range 128).map (fun n => UInt8.ofNat ((n+n/9)%7)),
    (List.range 256).map (fun n => UInt8.ofNat ((n*n+n/3)%127))]
  for (v,id) in data.zipIdx do
    for depth in [0,1,4,8,16] do FCalendarStudy.test id v depth
