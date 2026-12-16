import RCompress.Formats.Zstd.Templates.ReusedPair

open RCompress Zstd Templates Huffman
def main : IO Unit := do
  IO.println "start,left,right,install,repeat_fresh,bytes_saved"
  for a in ([0,4,48,97,113,129,240] : List Pairs.Origin) do
    for n in [0,1,6,16,30,38,39,128,1023,1024] do
      let xs := (List.range n).map (fun i => Pairs.restore a (i%16))
      let ys := (List.range (n+1)).map (fun i => Pairs.restore a ((i*7)%16))
      let v := install a xs ys
      let f := Plan.mk a true
      let r := wrap [f.block false xs,f.block true ys]
      unless readSeriesFast http (2*n+1) v == some (xs++ys) &&
          readSeriesFast http (2*n+1) r == some (xs++ys) &&
          v.length+Reduction.bound a == r.length do throw <| IO.userError "reuse"
      IO.println s!"{a.val},{n},{n+1},{v.length},{r.length},{r.length-v.length}"
