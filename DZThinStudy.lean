import RCompress.Cost.UnitScreening

open RCompress Wire LZ Deflate Deflate.Describe

namespace DZThinStudy

def check (name : String) (b : Dynamic.Books) (m : Dynamic.Metadata) : IO Unit := do
  let xs := b.literals++b.distances
  let p := prices m
  let fast := Number.Cut.price p xs
  let old := (solve p xs).map Quote.price
  let trials := Finite.queries p xs
  let work := Number.Cut.work p xs
  let marked := Obligation.fastBound b
  let floorWork := Number.Cut.work Obligation.unitRate xs
  unless fast == old && work ≤ xs.length && work ≤ trials && xs.length ≤ 318 &&
      marked == Obligation.proposed b && floorWork ≤ xs.length do throw <| IO.userError "price"
  for a in batches xs do
    unless Number.Cut.menu p a.value false a.size == Number.menu p a.value false a.size do
      throw <| IO.userError "order"
  IO.println s!"{name},{xs.length},{(batches xs).length},{Describe.work xs},{trials},{work},{fast.getD 0},{floorWork},{marked}"

def all (name : String) (b : Dynamic.Books) : IO Unit := do
  for (fields,i) in Dynamic.menu.zipIdx do
    let some m := Dynamic.plan b fields | throw <| IO.userError "alphabet"
    check s!"{name}-{i}" b m

end DZThinStudy

def main (args : List String) : IO Unit := do
  IO.println "case,widths,runs,dp_options,full,trimmed,command_bits,lower_probes,lower_bits"
  if args.isEmpty then
    DZThinStudy.check "peak" Finite.Test.exampleBook Finite.Test.exampleMeta
    DZThinStudy.all "empty" (Training.train [])
    DZThinStudy.all "dense" Dynamic.dense
    for k in [1,2,3,5,7,9,15,19,53,104,130,160,190,222,254,256] do
      let ts := (List.range k).map (Token.lit ∘ UInt8.ofNat)
      DZThinStudy.all s!"order{k}" (Training.train ts)
  else
    for f in args do
      let xs := (← IO.FS.readBinFile f).toList
      let ts := (Training.shortest 65536 16).tokens [] xs
      DZThinStudy.all ((System.FilePath.mk f).fileName.getD f) (Training.train ts)
