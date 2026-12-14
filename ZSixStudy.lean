import RCompress.Cost.SixSites
import RCompress.Experiments.CompactBlocks

open RCompress Zstd Zstd.Compact

namespace ZSixStudy

def verify (xs : Bytes) : IO Unit := do
  let some _ := Literals.Short.divide xs | throw <| IO.userError "cut required"
  let a := ([0,19,5]++xs++[128,0,1]).toArray
  for p in [Seq.Count.Rule.firstByte,.numeric] do
    let answer := Six.ask p (range a 3 xs.length)
    let b := Block.mk false 2 xs.length xs
    unless (patch p b != b) == answer && (Six.sites xs).length == 6 do
      throw <| IO.userError "decision"

def grid : IO Unit := do
  let mut cases := 0
  let mut wide := 0
  for (k,f) in Cases.shapes do
    for n in [6,7,31,32,127,256] do
      for b in Cases.choices k n 1 f false do
        for i in [:b.size+1] do
          let xs := b.payload.take i
          if (Literals.Short.divide xs).isSome then
            verify xs
            cases := cases+1
            if Six.next xs == 2 then wide := wide+1
  for n in [6,7,16,1023,1024,4095,4096,16383,16384,16385,65535,131072] do
    for m in [6,1023,1024,16383,16384,65537] do
      for k in [2,3] do
        for lead in Cases.headers k n m true do
          for tail in [[],[128],[128,0],[128,1],[128,127],[128,128],[0,0]] do
            let xs := lead++List.replicate m 0++tail
            verify xs
            cases := cases+1
            if Six.next xs == 2 then wide := wide+1
  let skipped := (Challenge.large.edit 1 0).bytes
  unless Six.ask .firstByte (Six.get skipped) && !Challenge.changed skipped &&
      (Literals.Short.divide skipped).isNone do throw <| IO.userError "counterexample"
  IO.println s!"{cases} certified cuts, {wide} five-byte headers, both count rules"

def corpus (files : List String) : IO Unit := do
  IO.println "file,mode,blocks,five,changed"
  for path in files do
    let key := (System.FilePath.mk path).fileName.getD "input"
    for mode in ["1","3","9","19","group-priced-4096-16"] do
      let wire := (← IO.FS.readBinFile (path++"."++mode++".zst")).toList
      let some fs := readSeries (wire.length/8) wire | throw <| IO.userError "series"
      let mut count := 0
      let mut wide := 0
      let mut changed := 0
      for f in fs do
        let .standard _ bs _ := f | continue
        for b in bs do
          if b.kind != 2 then continue
          verify b.payload
          if Six.next b.payload == 2 then wide := wide+1
          if Six.ask .firstByte (Six.get b.payload) then changed := changed+1
          count := count+1
      IO.println s!"{key},{mode},{count},{wide},{changed}"

end ZSixStudy

def main (args : List String) : IO Unit := do
  if args.isEmpty then ZSixStudy.grid else ZSixStudy.corpus args
