import RCompress.Formats.Zstd.Templates.Schedule.BlockGrammar

open RCompress Zstd Templates Templates.Schedule

def main : IO Unit := do
  IO.println "chunks,marks,blocks,lastFlags,wireBytes"
  for n in [1,2,3,7,8,13,31,100] do
    let chunks := (List.range n).map (fun i => (List.range (i%16)).map UInt8.ofNat)
    for stride in [1,2,5,17,101] do
      let marks := ((List.range n).reverse.filter (fun i => i%stride == 0)).map (fun i => Mark.mk i 0)
      let blocks := render none marks n chunks
      let finals := blocks.filter Block.last
      let raw := Group.body blocks
      let parsed := (readBlocks 131072 n raw).map (fun (bs,rest) => (bs.length,rest.length))
      unless blocks.length == n && finals.length == 1 && parsed == some (n,0) do
        throw <| IO.userError "shape"
      IO.println s!"{n},{marks.length},{blocks.length},{finals.length},{raw.length}"
