import RCompress.StudyBase

open RCompress Wire PrefixCode Brotli.Write Brotli.Write.Train
namespace Trial

def product (values : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 =>
    let rest := product values n
    values.flatMap fun i => rest.map (i::·)

def expand (counts : List Nat) :=
  counts.zipIdx.flatMap fun (amount,i) => List.replicate amount i

def string (v : List Nat) := String.intercalate "-" (v.map toString)
def widths (b : Book) (n : Nat) := (List.range n).map (fun i => (b.word i).length)

def check (xs : List Nat) (n : Nat) (x : Entry) : IO Unit := do
  let some (c,[]) := (Brotli.prefixCode n).run x.book.bits
    | throw <| IO.userError "bad emitted header"
  unless cost x.book xs == x.data do throw <| IO.userError "wrong price"
  for i in xs.eraseDups do
    unless c.symbol.run (x.book.word i) == some (i,[]) do throw <| IO.userError "wrong word"

def oracle (size : Nat) : IO Unit := do
  let mut problems := 0
  let mut entries := 0
  let mut priced := 0
  let mut strict := 0
  let mut good := 0
  let mut holes := 0
  let mut worst := 0
  let mut direct := 0
  IO.println "n,weights,pureData,pureHead,sweepData,sweepHead,bestData,bestHead,pureWidths,sweepWidths,bestWidths"
  for n in [2:size+1] do
    let pool := Oracle.precompute n
    unless pool.length == (Oracle.layouts n n 32768).length do throw <| IO.userError "missing row"
    entries := entries+pool.length
    let mut trial := 0
    for hist in product [0,1,2,5] n do
      let xs := expand hist
      let some a := quick n xs | throw <| IO.userError "quick"
      let some b := fitBooks n xs | throw <| IO.userError "sweep"
      let some g := Oracle.lookup pool n xs | throw <| IO.userError "oracle"
      check xs n a
      check xs n b
      check xs n g
      unless a.data ≤ g.data && g.total ≤ b.total && b.total ≤ a.total &&
          a.total + floor n ≤ g.total + a.book.bits.length do
        throw <| IO.userError s!"comparison error {hist}"
      let win := b.total > g.total
      let extra := (List.range n).any fun i => hist[i]! == 0 && !(g.book.word i).isEmpty
      if a.total > g.total then strict := strict+1
      if b.total < a.total then good := good+1
      if extra then holes := holes+1
      let loss := b.total - g.total
      if n ≤ 3 || (trial ≤ 1 && win) || (trial < 4 && loss > worst) then
        let some plain := Oracle.exact n xs | throw <| IO.userError "uncached"
        if plain.total != g.total then throw <| IO.userError "cache disagreement"
        direct := direct+1
        trial := trial+1
      if win || a.total > b.total then
        IO.println s!"{n},{string hist},{a.data},{a.book.bits.length},{b.data},{b.book.bits.length},{g.data},{g.book.bits.length},{string (widths a.book n)},{string (widths b.book n)},{string (widths g.book n)}"
      worst := max worst loss
      problems := problems+1
      if !Uniform xs then priced := priced + (Oracle.scores pool hist xs).length
  IO.eprintln s!"{problems} histograms, {entries} headers, {priced} prices, {direct} uncached"
  IO.eprintln s!"{strict} payload losses, {good} depth gains, {holes} unused winners, worst remaining {worst} bits"

structure Count where
  depths : Nat := 0
  distinct : Nat := 0
  measured : Nat := 0
  paid : Nat := 0
  winning : Nat := 0

def account (ws : List Nat) (selected : Entry) : IO Count := do
  if Uniform ws then return {}
  let hist := histogram 256 ws
  let rows := bank hist
  let mut charge := 0
  let mut best := none
  let mut tried := 0
  let mut idx := 0
  let mut win := 0
  for row in rows do
    let some x := quote hist row | throw <| IO.userError "row"
    idx := idx+1
    if let some old := best then
      if reject hist old row then
        unless old.total ≤ x.total do throw <| IO.userError "false elimination"
        continue
    tried := tried+1
    if let some old := best then
      if old.total ≤ x.total then continue
    best := some x
    charge := x.total
    win := idx
  unless charge == selected.total do throw <| IO.userError "search mismatch"
  return ⟨(depths hist).length,rows.length,tried,charge,win⟩

def columns := "input,segment,bytes,symbols,caps,distinct,priced,position,trainHeader,trainBody,depthHeader,depthBody,trainBytes,depthBytes,flatBytes,storedBytes,autoBytes"

def record (name label : String) (xs : Bytes) : IO Unit := do
  let ws := symbols xs
  let a := plan .payload xs
  let b := plan .sweep xs
  let c := plan .mix xs
  let tally ← account ws b
  let n := xs.length
  let raw := Brotli.storedSize n
  let fixed := (Flat.inspect xs).price
  let best := min raw (prediction n c)
  let size := prediction n b
  unless b.total ≤ a.total && best == min raw (min fixed size) &&
      (adaptive xs).length == best do throw <| IO.userError "block size"
  let distinct := (PM.active (histogram 256 ws)).length
  IO.println s!"{name},{label},{n},{distinct},{tally.depths},{tally.distinct},{tally.measured},{tally.winning},{a.book.bits.length},{a.data},{b.book.bits.length},{b.data},{prediction n a},{size},{fixed},{raw},{best}"

def corpus (file : String) : IO Unit := do
  let input ← IO.FS.readBinFile file
  let name := (System.FilePath.mk file).fileName.getD file
  IO.println columns
  record name "whole" input.toList
  for n in [64,256,1024] do record name s!"head{n}" (input.extract 0 n).toList
  for start in [0:input.size:16384] do record name (toString start) (input.extract start (start+16384)).toList

def fixtures (dir : System.FilePath) : IO Unit := do
  let some data := Brotli.standard | throw <| IO.userError "dictionary"
  IO.FS.createDirAll dir
  let mut i := 0
  for xs in [[0],[255],List.replicate 91 7,[1,2,3,4,5,5],[0,127,0,255],
      (List.range 256).map UInt8.ofNat] ++
      ([2,3,4,5,6,7,8,9,16,24,31,63,128,255].map (fun n =>
        (expand ((List.range n).map fun k => (3*k%n)+1)).map UInt8.ofNat)) do
    let choices := [writeBlock .payload xs,writeBlock .sweep xs,adaptive xs]
    for wire in choices do
      unless Brotli.decompress data xs.length wire == some xs do
        throw <| IO.userError s!"literal rejection {i}"
      IO.FS.writeBinFile (dir / s!"t{i}.bin") ⟨xs.toArray⟩
      IO.FS.writeBinFile (dir / s!"t{i}.br") ⟨wire.toArray⟩
      i := i+1

end Trial

def main (args : List String) : IO Unit := do
  match args with
  | ["--small"] => Trial.oracle 5
  | ["--vectors",dir] => Trial.fixtures dir
  | ["--oracle"] => Trial.oracle 6
  | [file] => Trial.corpus file
  | _ => throw <| IO.userError "TrainStudy --small | --oracle | --vectors DIR | file"
