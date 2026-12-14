import RCompress.StudyBase

open RCompress Zstd Zstd.Huffman Zstd.Huffman.Exchange

/-- Local study. Each literal pool starts without a prior tree. -/
structure Work where
  pools : Nat := 0
  input : Nat := 0
  stored : Nat := 0
  trained : Nat := 0
  chosen : Nat := 0
  trials : Nat := 0
  scored : Nat := 0
  grouped : Nat := 0
  priced : Nat := 0
  skipped : Nat := 0
  fits : Nat := 0
  wins : Nat := 0
  largest : Nat := 0

def inspect (w : Work) (xs : Bytes) (check : Bool) : IO Work := do
  let a := Literals.adaptive none xs
  let result := Exchange.run none xs
  let store := (Literals.store xs).length
  let gain := a.size-result.size
  unless result.size ≤ a.size && a.size ≤ store && gain ≤ slack xs.length do
    throw <| IO.userError "gain bounds"
  let common := {w with
    pools := w.pools+1, input := w.input+xs.length,
    trained := w.trained+a.size, chosen := w.chosen+result.size, stored := w.stored+store,
    wins := w.wins + (decide (0 < gain)).toNat, largest := max w.largest gain}
  unless Training.varied xs do return common
  let b := Training.book xs
  let o := summarize b xs
  let possible := totalPrice b o xs.length < a.size + slack xs.length
  let raw := Trial.all b
  let groups := Trial.survivors b o
  let filtered := Trial.finalists b xs.length a.size o
  if check then
    let brute := exhaustive xs a b
    unless brute.size == result.size && brute.size == brute.data.length &&
        result.size == result.data.length do throw <| IO.userError "exhaustive exchange mismatch"
    let some (restored,_,[]) := Literals.read none xs.length result.data
      | throw <| IO.userError "failed exchange read"
    unless restored == xs do throw <| IO.userError "literal decode"
  unless filtered.length ≤ groups.length && groups.length ≤ 30 && groups.length ≤ raw.length &&
      raw.length ≤ 759 && (possible || a.size == result.size) do
    throw <| IO.userError "group bounds"
  return {common with
     fits := w.fits+1,
     trials := w.trials+raw.length,
     scored := w.scored + if possible then raw.length else 0,
     grouped := w.grouped + if possible then groups.length else 0,
     priced := w.priced + if possible then filtered.length else 0,
     skipped := w.skipped + if possible then 0 else 1}

def report (name mode : String) (n : Nat) (w : Work) : IO Unit := do
  IO.println s!"{name},{mode},{n},{w.pools},{w.input},{w.stored},{w.trained},{w.chosen},{w.trials},{w.scored},{w.grouped},{w.priced},{w.skipped},{w.wins},{w.largest},{w.fits}"
  (← IO.getStdout).flush

def file (path : String) : IO Unit := do
  let xs := (← IO.FS.readBinFile path).toList
  let name := (System.FilePath.mk path).fileName.getD path
  for n in [512,4096,32768] do
    let mut all : Work := {}
    let mut pool : Work := {}
    let mut left := xs
    for _ in [:Group.turns xs n+1] do
      let (part,tail) := left.splitAt n
      left := tail
      all ← inspect all part false
      pool ← inspect pool (Group.literals (Group.greedy n 16) part) false
    report name "identity" n all
    report name "greedy" n pool

def stress : IO Unit := do
  for n in [128,1023,1024,2048] do
    let mut stats : Work := {}
    for j in [1:65] do
      let mut state := j*311+2
      let mut xs := #[]
      let high := [32,120,128,255][j%4]!
      for _ in [:n] do
        state := state * 48271 % 2147483647
        let a := state % (5+j%17)
        let x := if a < 3 then high - a else a-3
        xs := xs.push (UInt8.ofNat x)
      stats ← inspect stats xs.toList true
    report "stress" "independent" n stats

structure Point where
  name : String
  size : Nat
  fits : Nat
  scored : Nat
  priced : Nat

def Point.dominates (a b : Point) :=
  a.size ≤ b.size && a.fits ≤ b.fits && a.scored ≤ b.scored && a.priced ≤ b.priced &&
  (a.size < b.size || a.fits < b.fits || a.scored < b.scored || a.priced < b.priced)

def frontier (file : String) : IO Unit := do
  let rows := (← IO.FS.lines file).extract 1
  let mut total := Array.replicate 13 0
  let mut retained := 0
  IO.println "input,parser,block,mode,section_bytes,training_jobs,move_prices,tree_prices,frontier"
  for line in rows do
    let parts := line.splitOn ","
    let some numbers := (parts.drop 3).mapM String.toNat?
      | throw <| IO.userError "bad numeric field"
    let a := numbers.toArray
    unless a.size == 13 do throw <| IO.userError "expected ExchangeStudy CSV"
    total := total.mapIdx fun i n => n + a[i]!
    let name := String.intercalate "," (parts.take 3)
    let options : List Point := [
      ⟨"store",a[2]!,0,0,0⟩,⟨"train",a[3]!,a[12]!,0,0⟩,
      ⟨"exchange",a[4]!,a[12]!,a[6]!,a[8]!⟩,⟨"all",a[4]!,a[12]!,a[5]!,a[5]!⟩]
    for opt in options do
      let keep := !options.any (·.dominates opt)
      if keep && opt.name == "exchange" then retained := retained+1
      IO.println s!"{name},{opt.name},{opt.size},{opt.fits},{opt.scored},{opt.priced},{keep}"
  IO.eprintln s!"{rows.size} workloads, {retained} retain exchange"
  IO.eprintln s!"{total[0]!} pools, {total[10]!} wins, {total[3]!-total[4]!} saved"
  IO.eprintln s!"{total[5]!} possible, {total[6]!} scored, {total[7]!} groups, {total[8]!} priced"

def main (args : List String) : IO Unit := do
  if args == ["--reversal"] then
    let a : Bytes := [0,1,1] ++ List.replicate 32 2 ++ [120]
    let b : Bytes := List.replicate 34 1 ++ [2,120]
    return ← (← IO.getStdout).write ⟨(a ++ b).toArray⟩
  if let ["--frontier",path] := args then return ← frontier path
  IO.println "input,parser,block,pools,literals,stored,trained,exchange,trials,scored,groups,priced,skipped,wins,max_gain,fits"
  if args == ["--oracle"] then return ← stress
  for f in args do file f
