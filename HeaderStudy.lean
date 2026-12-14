import RCompress.StudyBase
open RCompress Deflate Deflate.Dynamic Deflate.Describe

def report (name : String) (b : Books) : IO Unit := do
  let ws := b.literals ++ b.distances
  let mut costs := #[]
  for tree in menu do
    let old := Dynamic.attempt .complete b tree
    let next := prepare .complete b tree
    unless old.map List.length == next.map Proposal.length do
      throw <| IO.userError s!"unequal prices {name}"
    costs := costs.push ((next.map Proposal.length).getD 0)
  let some z := best .complete b menu | throw <| IO.userError s!"no solution for {name}"
  let bs := z.bits
  let some (decoded,tail) := Dynamic.readHeader .complete bs |
    throw <| IO.userError s!"bad header {name}"
  unless tail.isEmpty && decoded.literals == b.literals && decoded.distances == b.distances &&
      bs.length == z.length do throw <| IO.userError "header disagreement"
  let groups := batches ws
  let biggest := ((groups.map Batch.size).max?).getD 0
  let trials := work ws
  let before := 156*ws.length
  let symbols := z.route.commands.map Run.symbol
  IO.println s!"{name},{ws.length},{ws.count 0},{groups.length},{biggest},{before},{trials},{costs[0]!},{costs[1]!},{costs[2]!},{z.length},{symbols.length},{symbols.count 16},{symbols.count 17},{symbols.count 18}"
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  IO.println "input,widths,zeroes,runs,longest,all_per_tree,generated_per_tree,direct,favor,balanced,best,commands,c16,c17,c18"
  if args.isEmpty then
    report "dense" Dynamic.dense
    report "empty" (Training.train [])
    report "single" (Training.train [.lit 65])
  for path in args do
    let xs := (← IO.FS.readBinFile path).toList
    let ts := (Training.shortest 65536 16).tokens [] xs
    report ((System.FilePath.mk path).fileName.getD path) (Training.train ts)
