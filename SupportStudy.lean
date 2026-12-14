import RCompress.StudyBase
open RCompress Wire PrefixCode Brotli.Write Brotli.Write.Train

namespace Trial

def inputs : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 =>
    let tail := inputs n
    [0,1,2,5].flatMap (fun b => tail.map (b::·))

def events (xs : List Nat) := xs.zipIdx.flatMap (fun (n,i) => List.replicate n i)

def oracle (lo hi : Nat) : IO Unit := do
  IO.println "alphabet,cases,originalMisses,additionalWins,remainingMisses,remainingBits,worst"
  for n in [lo:hi+1] do
    let index := Oracle.precompute n
    let mut count := 0
    let mut losses := 0
    let mut gains := 0
    let mut extra := 0
    let mut more := 0
    let mut worst := 0
    for h in inputs n do
      let xs := events h
      let some base := fitBooks n xs | throw <| IO.userError "no original"
      let some filled := Extension.search 21 n xs | throw <| IO.userError "no extension"
      let some ref := Oracle.lookup index n xs | throw <| IO.userError "no global optimum"
      unless base.total ≥ filled.total && filled.total ≥ ref.total do
        throw <| IO.userError s!"inconsistent solve {n} {h}"
      let some (c,[]) := (Brotli.prefixCode n).run filled.book.bits
        | throw <| IO.userError "rejected"
      unless cost filled.book xs == filled.data &&
          xs.all (fun i => c.symbol.run (filled.book.word i) == some (i,[])) do
        throw <| IO.userError "script"
      let loss := filled.total-ref.total
      count := count+1
      if base.total > ref.total then losses := losses+1
      if base.total > filled.total then gains := gains+1
      if loss > 0 then
        more := more+1
        extra := extra+loss
        worst := max worst loss
    IO.println s!"{n},{count},{losses},{gains},{more},{extra},{worst}"
    (← IO.getStdout).flush

def report := "input,segment,bytes,budget,threshold,trainings,distinct,priced,extra,header,payload,block,adaptive,bitFrontier,byteFrontier"

def record (name label : String) (xs : Bytes) : IO Unit := do
  let symbols := symbols xs
  let hist := histogram 256 symbols
  let observed := (PM.active hist).length
  let compressed := (Flat.inspect xs).price
  let k := xs.length
  let control := min compressed (Brotli.storedSize k)
  if Uniform symbols then
    let some x := Extension.search 21 256 symbols | throw <| IO.userError "singleton"
    let bytes := prediction k x
    IO.println s!"{name},{label},{k},0,0,0,0,0,0,{x.book.bits.length},{x.data},{bytes},{min bytes control},true,true"
    return
  let mut best : Option Entry := none
  let mut winner := 0
  let mut distinct := 0
  let mut checked := 0
  let mut trained := 0
  let mut prev := none
  let mut prevSize := none
  let mut order := []
  for (t,j) in (Extension.steps hist 21).zipIdx do
    let base := Extension.family hist t
    let candidates := (distinctRows base).reverse
    let extra := (PM.active (PM.Gaps.mask t hist)).length-observed
    order := order ++ candidates
    trained := trained + base.length
    distinct := distinct + candidates.length
    for w in candidates do
      if let some x := best then
        if reject hist x w then continue
      checked := checked+1
      let some y := quote hist w | throw <| IO.userError "failed to price"
      if let some x := best then
        if x.total ≤ y.total then continue
      best := some y
      winner := extra
    let some here := best | throw <| IO.userError "no feasible widths"
    let bytes := prediction k here
    let auto := min bytes control
    let bit := here.total < prev.getD (here.total+1)
    let byte := auto < prevSize.getD (auto+1)
    IO.println s!"{name},{label},{k},{j},{t},{trained},{distinct},{checked},{winner},{here.book.bits.length},{here.data},{bytes},{auto},{decide bit},{decide byte}"
    prev := some here.total
    prevSize := some auto
  unless order == Extension.rows hist 21 do throw <| IO.userError "wrong branch order"
  let some result := Extension.search 21 256 symbols | throw <| IO.userError "search rejected"
  unless prev == some result.total && cost result.book symbols == result.data do
    throw <| IO.userError "replay"
  let some (c,[]) := (Brotli.prefixCode 256).run result.book.bits | throw <| IO.userError "wire"
  for i in [:hist.length] do
    if hist[i]! > 0 && c.symbol.run (result.book.word i) != some (i,[]) then
      throw <| IO.userError "coverage"

def corpus (file : String) : IO Unit := do
  let input ← IO.FS.readBinFile file
  let name := (System.FilePath.mk file).fileName.getD file
  IO.println report
  record name "whole" input.toList
  for n in [64,256,1024] do record name s!"head{n}" (input.extract 0 n).toList
  for n in [0:input.size:16384] do record name (toString n) (input.extract n (n+16384)).toList

def save (dir : System.FilePath) (name : String) (xs wire : Bytes) : IO Unit := do
  let some data := Brotli.standard | throw <| IO.userError "dictionary"
  unless Brotli.decompress data xs.length wire == some xs do throw <| IO.userError name
  IO.FS.writeBinFile (dir / (name ++ ".bin")) ⟨xs.toArray⟩
  IO.FS.writeBinFile (dir / (name ++ ".br")) ⟨wire.toArray⟩

def fixtures (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  for (name,b) in [("original",Hole.original),("exact",Hole.tight),("dense",Hole.dense)] do
    save dir name Hole.data (packed b Hole.data)
  let peak := (events PM.Gaps.peaks).map UInt8.ofNat
  for (name,xs) in [("witness",Hole.data),("peak",peak)] do
    for k in [0,1,21] do
      let h := Extension.result k xs
      save dir s!"{name}-{k}" xs (packed h.book xs)
      save dir s!"{name}-{k}-auto" xs (Extension.encode k xs)

end Trial

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => Trial.oracle 2 6
  | ["--vectors",dir] => Trial.fixtures dir
  | [file] => Trial.corpus file
  | _ => throw <| IO.userError "SupportStudy --oracle | --vectors DIR | file"
