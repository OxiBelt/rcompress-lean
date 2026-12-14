import RCompress.Cost.FillerOptimal
import RCompress.Cost.FillerFamily
import RCompress.Formats.Gzip.Member

open RCompress Wire Deflate Splice
open RCompress.Deflate.Splice.Filler (Hint Delta)

namespace FillerStudy

def census : IO Unit := do
  IO.println "repeat16,long_zero,direct_zero,direct_four,90,91,92,93,94,95,96,97"
  for s in Filler.pool do
    let counts := (List.range 8).map fun e =>
      Filler.pairs.countP (fun rd => Filler.amount s rd.1 rd.2 == 33+e)
    let fields := (Filler.lengths s ++ counts).map toString
    IO.println (String.intercalate "," fields)

def trial (dir : System.FilePath) (v : Hint) (e : Delta) : IO Unit := do
  let i := (12-e.val)%8
  let xs : Bytes := List.replicate i 255
  let input := xs ++ [42]
  let start := fixedBlock false (xs.map LZ.Token.lit)
  let (s,_) := Writer.bulk {} start
  let final := Filler.append s v e
  let rest := fixedBlock true [.lit 42]
  let raw := final.finish ++ pack rest
  let block := (Filler.block v e).bits start.length false
  unless Filler.choose start.length == e && block.length == 90+e.val &&
      block.take 7 == [false,false,true] ++ low 4 v.val &&
      raw == pack (start++block++rest) && final.phase == 0 &&
      inflate input.length raw == some input do throw <| IO.userError "assembly"
  let key := s!"{v.val}-{e.val}"
  IO.FS.writeBinFile (dir / (key++".bin")) ⟨input.toArray⟩
  IO.FS.writeBinFile (dir / (key++".gz")) ⟨(Gzip.wrap {} input raw).toArray⟩
  IO.println s!"{v.val},{e.val},{start.length%8},{block.length},{Filler.firstWord v e},{Filler.secondWord v e},{raw.length}"

end FillerStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--census"] => FillerStudy.census
  | [dir] =>
    IO.FS.createDirAll dir
    IO.println "hlit,extra,phase,bits,first56,second,raw_bytes"
    for v in List.finRange 16 do
      for e in List.finRange 8 do FillerStudy.trial dir v e
  | _ => throw <| IO.userError "FillerStudy DIR | --census"
