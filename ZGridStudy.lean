import RCompress.Cost.GridBranch
import RCompress.Formats.Zstd.GridRobust
import RCompress.Formats.Zstd.WireNeed

open RCompress Zstd

namespace ZGridStudy

def values :=
  [0,1,1022,1023,1024,1025,2^64-1,2^64] ++
    ((List.range 256).flatMap fun i =>
      let n := windowSize i
      let gap := windowSize (i+1) - n
      [n-1,n,n+1,n+gap/2,n+gap-1])

def caps := [0,1023,1024,131072,httpMax,windowSize 255-1,windowSize 255,2^64]

def descent (n : Nat) : Grid.Tree → Nat
  | .ret _ => 0
  | .test f a b => 1 + if f n then descent n a else descent n b

def sweep : IO Unit := do
  IO.println "cap,queries,success,linear_tests,branch_tests,biggest_slack"
  let table := ((List.range 256).map fun i => (i.toUInt8,windowSize i))
  for cap in caps do
    let tree := Grid.Tree.balanced cap
    let mut success := 0
    let mut scan := 0
    let mut branch := 0
    let mut excess := 0
    for n in values do
      let expect := (table.find? fun (_,w) => n ≤ w && w ≤ cap).map Prod.fst
      unless Grid.choose n cap == expect && tree.run n == expect do
        throw <| IO.userError "descriptor"
      if let some x := expect then
        success := success+1
        scan := scan+x.toNat+1
        excess := max excess (windowSize x.toNat - n)
      else scan := scan+256
      let ticks := descent n tree
      if ticks > 9 then throw <| IO.userError "depth"
      branch := branch+ticks
    IO.println s!"{cap},{values.length},{success},{scan},{branch},{excess}"

def corpus (file : String) : IO Unit := do
  let name := (System.FilePath.mk file).fileName.getD file
  for mode in ["1","3","9","19","group-priced-4096-16"] do
    let xs := (← IO.FS.readBinFile (file ++ "." ++ mode ++ ".zst")).toList
    let some (.standard h bs _,[]) := readFrame xs | throw <| IO.userError "wire"
    let some a := Projection.scan noTracks 0 bs | throw <| IO.userError "body"
    let n := a.need.both
    let some wd := Grid.choose n httpMax | throw <| IO.userError "window"
    let w := windowSize wd.toNat
    let s := (List.range 256).find? fun i => n ≤ windowSize i
    unless s == some wd.toNat && n ≤ w && a.count == (← IO.FS.readBinFile file).size do
      throw <| IO.userError "grid"
    let common := Grid.ceiling a.need.rfc == Grid.ceiling a.need.inclusive
    IO.println s!"{name},{mode},{h.window},{a.count},{a.need.rfc},{a.need.inclusive},{wd.toNat},{w},{w-n},{common}"

end ZGridStudy

def main (args : List String) : IO Unit := do
  if args.isEmpty then return ← ZGridStudy.sweep
  IO.println "file,level,source,output,rfc,inclusive,wd,rounded,slack,same"
  for file in args do ZGridStudy.corpus file
