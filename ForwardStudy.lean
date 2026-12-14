import RCompress.StudyBase

open RCompress Zstd Zstd.Huffman Zstd.Huffman.Forward

structure Usage where
  bytes : Nat := 6
  literals : Nat := 0
  coded : Nat := 0
  fresh : Nat := 0
  reused : Nat := 0
  one : Nat := 0
  four : Nat := 0
  rounds : Nat := 0
  bits : Nat := 0
  peakBits : Nat := 0
  peakJoined : Nat := 0
  late : Nat := 0
  long : Nat := 0
  lookup : Nat := 0
  maximum : Nat := 0

def inspectLane (u : Usage) (widths : Array Wire.Descending.Code)
    (phase : Nat) (xs : Bytes) : IO Usage := do
  let mut left := (Wire.Descending.start phase).rest.size
  let mut maxBits := u.peakJoined
  let mut widest := u.maximum
  let mut long := u.long
  let mut two := u.late
  let mut sum := 0
  for x in xs do
    let some c := widths[x.toNat]? | throw <| IO.userError "symbol range"
    let k := c.size.toNat
    let joined := k+left
    maxBits := max joined maxBits
    widest := max widest c.data.toNat
    long := long + (decide (8 < k)).toNat
    two := two + (decide (16 ≤ joined)).toNat
    sum := sum+k
    left := joined%8
  unless sum == phase && left == 0 && maxBits ≤ 18 do throw <| IO.userError "bit accounting"
  return {u with
    peakJoined := maxBits, late := two, long := long, maximum := widest,
    bits := u.bits+sum, peakBits := max u.peakBits sum}

def report (name mode : String) (src : Group.Source) (xs : Bytes) : IO Unit := do
  let e := Group.withTrees Forward.scheme src
  let mut left := xs
  let mut state := noTracks
  let mut u : Usage := {}
  let blocks := Group.turns xs 131072+1
  for i in [:blocks] do
    let (part,tail) := left.splitAt 131072
    left := tail
    let (raw,next) := Group.pick e state part (i+1 == blocks)
    state := next
    let pool := Group.literals src part
    u := {u with bytes := u.bytes+3+raw.payload.length, literals := u.literals+pool.length}
    if raw.kind != 2 then continue
    let kind := (raw.payload.headD 0).toNat%4
    if kind < 2 then continue
    let some b := next.tree | throw <| IO.userError "no book"
    unless Compact b do throw <| IO.userError "unsupported table"
    let tab := table b
    let small := byteTable b
    let some p := price b pool (Literals.layout pool.length)
      | throw <| IO.userError "missing literal"
    let scalarBytes := p.write tab pool
    unless p.bytes == scalarBytes.length && encode b pool p == scalarBytes &&
        small.size == b.widths.length do throw <| IO.userError "lane mismatch"
    u := {u with
      coded := u.coded + pool.length, fresh := u.fresh+(decide (kind = 2)).toNat,
      reused := u.reused+(decide (kind = 3)).toNat, lookup := u.lookup + small.size}
    match p with
    | .one x =>
      u := {u with one := u.one+1, rounds := u.rounds+pool.length}
      u ← inspectLane u small x pool
    | .four x y z d =>
      u := {u with four := u.four+1, rounds := u.rounds+chunk pool.length}
      u ← inspectLane u small x (Literals.lane pool 0)
      u ← inspectLane u small y (Literals.lane pool 1)
      u ← inspectLane u small z (Literals.lane pool 2)
      u ← inspectLane u small d (Literals.fourth pool)
  unless left.isEmpty && u.rounds ≤ u.coded && u.coded ≤ 4*u.rounds do
    throw <| IO.userError "lane bounds"
  IO.println s!"{name},{mode},{blocks},{u.bytes},{u.literals},{u.coded},{u.fresh},{u.reused},{u.one},{u.four},{u.rounds},{u.bits},{u.peakBits},{u.peakJoined},{u.late},{u.long},{u.lookup},{u.maximum}"
  (← IO.getStdout).flush

def summarize (path : String) : IO Unit := do
  let lines := (← IO.FS.lines path).extract 1
  for parser in ["identity","greedy","dp"] do
    let mut total := Array.replicate 16 0
    let mut maxNum := 0
    let mut maxBits := 0
    let mut full := 0
    for line in lines do
      let fields := line.splitOn ","
      if fields[1]! != parser then continue
      let some xs := (fields.drop 2).mapM String.toNat? | throw <| IO.userError "bad number"
      let v := xs.toArray
      unless v.size == total.size do throw <| IO.userError "bad row"
      total := total.mapIdx fun i n => n+v[i]!
      maxNum := max maxNum v[15]!
      maxBits := max maxBits v[10]!
      if v[11]! == 18 then full := full+1
    IO.println s!"{parser} bytes {total[1]!}, symbols {total[3]!}, rounds {total[8]!}, wide {total[13]!}, two stores {total[12]!}, peak bits {maxBits}, max numeral {maxNum}, full {full}"

def main (args : List String) : IO Unit := do
  if let ["--summary",path] := args then return ← summarize path
  IO.println "input,parser,blocks,bytes,literals,huffman,fresh,reused,one,four,rounds,bits,peak_stream_bits,peak_join,two_stores,wide_codes,table_cells,largest_numeral"
  for path in args do
    let xs := (← IO.FS.readBinFile path).toList
    let name := (System.FilePath.mk path).fileName.getD path
    report name "identity" Group.identity xs
    report name "greedy" (Group.greedy 65536 16) xs
    report name "dp" (Estimate.source 258 65536 16) xs
