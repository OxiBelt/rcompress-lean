import RCompress.Formats.Zstd.Reverse.MergeMeasure

open RCompress LZ Zstd Backward

def main : IO Unit := do
  IO.println "case,copies,tokens,checks,merges,output,commands,comparisons_plus_commands"
  for n in [0,1,2,3,4,8,16,32,64,128,256,512,1024] do
    let copies := List.replicate n (Token.copy 2 3)
    let alternating := (List.range n).map fun i => Token.copy (1+i%2) 3
    let separated := copies.flatMap fun t => [Token.lit 0,t]
    let mixed := (List.range n).map fun i => Token.copy (1+(i/7)%3) 3
    for (ts,id) in [copies,alternating,separated,mixed].zipIdx do
      let x := Fuse.measured ts
      let cmds := Joined.count x.output
      let total := x.checks+cmds
      unless x.output == Fuse.fold ts && x.merged == ts.length-x.output.length &&
          x.checks ≤ ts.length-1 && total ≤ ts.length-1+n do throw <| IO.userError "bound"
      IO.println s!"{id},{n},{ts.length},{x.checks},{x.merged},{x.output.length},{cmds},{total}"
