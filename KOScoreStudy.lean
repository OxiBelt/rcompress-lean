import RCompress.Formats.Zstd.Huffman.Reduction.CoverageCheck

open RCompress Zstd Huffman Alternating Reduction
def main : IO Unit := do
  IO.println "checked,violations,zero_hits,one_hit,separation"
  let values := reduced.map (fun p => splitOK p anchors)
  let unique := values.count true
  let hits := reduced.countP (fun p => !(bucket p anchors).isEmpty)
  unless unique == reduced.length && reduced.length == 23821 do
    throw <| IO.userError "coverage"
  IO.println s!"{values.length},{values.length-unique},{values.length-hits},{hits},{values.all (· == true)}"
