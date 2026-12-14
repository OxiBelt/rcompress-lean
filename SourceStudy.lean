import RCompress.StudyBase

open RCompress Zstd LZ

structure Costs where
  blocks : Nat := 0
  compressed : Nat := 0
  peakRing : Nat := 0
  peakBuffer : Nat := 0
  materialized : Nat := 0
  writes : Nat := 0
  spans : Nat := 0
  copied : Nat := 0
  dict : Nat := 0
  older : Nat := 0
  localRead : Nat := 0
  transitions : Nat := 0
  repeats : Nat := 0

def observe (c : Costs) (prior : Nat) (tracks : Tracks) (b : Block)
    (expected : Nat) : IO Costs := do
  if b.kind != 2 then return c
  let some (pool,_,rest) := Literals.read tracks.tree 131072 b.payload
    | throw <| IO.userError "literal data"
  let some (qs,_) := Seq.readSection tracks.tables rest | throw <| IO.userError "sequence data"
  let mut state := tracks.repeats
  let mut out := c
  let mut current := 0
  let mut copied := 0
  for q in qs do
    let some t := resolve state q.literals q.offset | throw <| IO.userError "sequence offset"
    state := t
    current := current+q.literals
    let (x,y,z) := SplitReplay.quota prior current t.first q.length
    let changes := [x,y,z].countP (· != 0) - 1
    unless x+y+z == q.length && changes ≤ 2 do throw <| IO.userError "copy classification"
    out := {out with
      copied := out.copied + q.length
      dict := out.dict+x
      older := out.older+y
      localRead := out.localRead+z
      transitions := out.transitions+changes
      repeats := out.repeats + (decide (q.offset ≤ 3)).toNat}
    current := current+q.length
    copied := copied+q.length
  unless copied+pool.length == expected do throw <| IO.userError "block count"
  return out

def report (name method : String) (dictionary : Dictionary) (data expected : Bytes) :
    IO Unit := do
  let some [.standard h blocks _] := readSeries (data.length/8) data
    | throw <| IO.userError "one standard frame required"
  let src := SplitReplay.source http h dictionary
  let mut ring := Ring.create 0
  let mut old := dictionary.tracks
  let mut position := 0
  let mut c : Costs := {}
  let mut left := expected
  let budget := expected.length
  let mut sizes := []
  for b in blocks do
    let some (out,next) := SplitReplay.buffered src old ring position (budget-position) b
      | throw <| IO.userError "rolling execution"
    unless out.toList == left.take out.size do throw <| IO.userError "source differs"
    -- Leave the retained suffix out of this counter. Only the array prefix
    -- built before each earlier compressed-block execution is charged.
    let history := min (src.window+1) position
    let earlier := if b.kind == 2 then history+src.dict.size else 0
    c ← observe c position old b out.size
    c := {c with
      blocks := c.blocks+1
      compressed := c.compressed + (decide (b.kind = 2)).toNat
      materialized := c.materialized+earlier
      peakRing := max c.peakRing ring.cells.size
      peakBuffer := max c.peakBuffer (ring.cells.size+out.size)}
    if !b.last then
      let cost := Ring.writes src.ceiling ring.cells.size out.size
      let spans := if cost == 0 then 0 else if src.ceiling ≤ out.size then 1
        else if ring.cells.size == src.ceiling && ring.cursor+out.size > src.ceiling then 2
        else if ring.cells.size < src.ceiling && ring.cells.size+out.size > src.ceiling then 2
        else 1
      c := {c with writes := c.writes+cost,spans := c.spans+spans}
      sizes := out.size :: sizes
      ring := ring.bulk src.ceiling out
    left := left.drop out.size
    position := position+out.size
    old := next
  unless left.isEmpty && position == expected.length && c.writes == Ring.traffic src.ceiling 0 sizes.reverse &&
      c.peakRing ≤ src.window && c.copied == c.dict+c.older+c.localRead do
    throw <| IO.userError "history bound"
  IO.println s!"{name},{method},{data.length},{position},{src.window},{src.dict.size},{c.blocks},{c.compressed},{c.materialized},{c.writes},{c.spans},{c.peakRing},{c.peakBuffer},{c.copied},{c.dict},{c.older},{c.localRead},{c.transitions},{c.repeats}"
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  IO.println "input,mode,bytes,output,window,dictionary,blocks,compressed,old_prefix,ring_writes,spans,peak_ring,peak_ring_block,copy_bytes,from_dict,from_ring,from_block,switches,repeats"
  if args == ["--dict"] then
    let some trained := readDictionary .rfc (← IO.FS.readBinFile "fixture.dict").toList
      | throw <| IO.userError "formatted dictionary"
    let some raw := rawDictionary (← IO.FS.readBinFile "grammar.lsp.head").toList
      | throw <| IO.userError "raw dictionary"
    report "alice29.txt.head" "formatted" trained (← IO.FS.readBinFile "alice.dict.zst").toList
      (← IO.FS.readBinFile "alice29.txt.head").toList
    report "grammar.lsp.bin" "raw" raw (← IO.FS.readBinFile "grammar.raw.zst").toList
      (← IO.FS.readBinFile "grammar.lsp.bin").toList
    return
  for file in args do
    let xs := (← IO.FS.readBinFile file).toList
    let name := (System.FilePath.mk file).fileName.getD file
    for mode in ["1","3","9","19","group-priced-4096-16"] do
      let data := (← IO.FS.readBinFile (file++"."++mode++".zst")).toList
      report name mode emptyDictionary data xs
