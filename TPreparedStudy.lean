import RCompress.Formats.Container.TilePrepared

open RCompress RCompress.Container Tiles Tiles.Blocks.Restart

def main : IO Unit := do
  let suffix : Wire.Bits := [true,false,false,true]
  IO.println "cap,depth,blocks,checked,empty_first,resource_first,stream_bits,starts,tariff_high,tariff_low"
  for c in [4,6,8,32,64,100,101,103] do
    for d in [1,2,4,8,16,32] do
      let p := Prepared.setup c d
      let mut tests := 0
      let mut total := 0
      let mut zeros := 0
      let mut size := 0
      let mut starts := 0
      let cases := (List.range 8).flatMap words ++
        [List.replicate 119 none,List.replicate 73 (some true),
          (List.range 229).map fun i => if ((i*73)+i/9)%11 < 7 then none else some (i%2 == 0)]
      for ts in cases do
        let gs := Blocks.pack c ts
        let rs := Prepared.select p gs
        let code := Prepared.encode c d ts
        unless rs == Fifo.plan c d gs && code == (rs.length,wire c d rs) &&
            Prepared.decode c d code.1 (code.2++suffix) == some (ts,suffix) do
          throw <| IO.userError "path"
        tests := tests+1
        total := total+gs.length
        zeros := zeros+(gs.filter (!lead ·)).length
        size := size+code.2.length
        starts := starts+code.1
      IO.println s!"{c},{d},{total},{tests},{zeros},{total-zeros},{size},{starts},{p.emptyFirst},{p.resourceFirst}"
