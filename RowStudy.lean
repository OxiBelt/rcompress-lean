import RCompress.StudyBase

open RCompress Zstd Zstd.BitPath

def study (name : String) (xs : Bytes) : IO Unit := do
  unless xs.length ≤ 4096 do throw <| IO.userError "expected a single block of at most 4096 bytes"
  let base := Estimate.source 128 4096 16
  let priced := base.tokens xs
  let guide := horizon priced
  let graph := Estimate.graph 128 4096 16 xs
  let bank := cache graph
  let fixed := score priced
  let raw := (selectBlock true xs).payload.length
  let first := 9 + min raw (Estimate.serialized priced)
  for (mode,limit) in [("fixed",32),("adaptive",guide)] do
    let table := BitPath.build graph limit
    let row := view table
    let mut nodes := 0
    let mut width := 0
    let mut triples := 0
    let mut inspected := 0
    let mut once := 0
    let mut repeated := 0
    for j in [:xs.length] do
      let live := (row j).length
      let times := visits j limit
      let seen := proposed bank row j
      nodes := nodes + live
      width := max width live
      if live == 3 then triples := triples + 1
      inspected := inspected + times
      once := once + seen
      repeated := repeated + seen*times
    let selected := ((start graph 0 :: row 0).minOn (fun x => x.label.bits) (by simp))
    let ts := selected.tokens graph
    let best := score ts
    let wire := 9 + min raw (Estimate.serialized ts)
    let some change := DP.coded true initial (Group.groups 0 ts) | throw <| IO.userError "lost path"
    let after := 9 + min raw ((Literals.store (Group.pool ts)).length + (Group.pack change).length)
    unless best == selected.label.bits && width ≤ 3 && nodes ≤ 3*xs.length && after ≤ wire &&
        repeated == charges graph limit bank row && LZ.decode Group.limits [] ts == some xs do
      throw <| IO.userError s!"bad exact table {name}"
    if guide ≤ limit && (best > fixed || wire > first + overhead xs.length) then
      throw <| IO.userError s!"bit or byte bound failed on {name}"
    IO.println s!"{name},{xs.length},{mode},{limit},{guide},{fixed},{best},{first},{wire},{after},{inspected},{once},{repeated},{nodes},{width},{triples}"
    (← IO.getStdout).flush

def stored (ts : List LZ.Token) :=
  Zstd.Quotient.literalSize (Group.pool ts) +
    Zstd.Quotient.sectionSize (Zstd.Quotient.tally (Group.groups 0 ts))

def search : IO Unit := do
  for n in [10:17] do
    for tail in Experiments.words n do
      if tail.head? != some 0 then continue
      let paths := LZ.enumerate Group.limits [] tail
      if paths.length < 3 then continue
      let options := paths.map fun ts => ((Group.pool ts).length,ts)
      let minLit := (options.map Prod.fst).min?.getD 0
      let endAt := 32 - minLit
      for l in [32-n:endAt] do
        let lead := (List.range l).map (fun i => UInt8.ofNat (i+3))
        let add := lead.map LZ.Token.lit
        let candidates := (options.filter (fun z => z.1+l < 32)).map fun z => add ++ z.2
        if candidates.isEmpty then continue
        let xs := lead ++ tail
        let best := (BitPath.full 64).tokens xs
        if (Group.pool best).length < 32 then continue
        let a := min xs.length (stored best)
        let some alt := candidates.find? (fun ts => stored ts < a) | continue
        IO.println s!"header witness n={n} leading={l} tail={tail} scores={score best},{score alt} bytes={a},{stored alt}"
        IO.println s!"optimal {repr (best.drop l)}"
        IO.println s!"shorter {repr (alt.drop l)}"
        return
    IO.println s!"searched to length {n}"
  IO.println "no witness"

def main (args : List String) : IO Unit := do
  if args == ["--search"] then return ← search
  IO.println "input,n,mode,horizon,needed,estimate_bits,exact_bits,estimate_bytes,exact_bytes,repriced_bytes,visits,once,repeated,labels,width,three"
  if args.isEmpty then
    for d in [1,3,17,251] do
      study s!"period-{d}" ((List.range 512).map fun i => UInt8.ofNat ((i%d)*29))
  for f in args do
    study ((System.FilePath.mk f).fileName.getD f) (← IO.FS.readBinFile f).toList
