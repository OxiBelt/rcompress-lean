import RCompress.StudyBase
open RCompress LZ Wire PrefixCode Brotli.Encode

namespace Study

def configs := (List.finRange 4).flatMap fun post =>
  (List.finRange 16).map fun direct => Config.mk post direct

def fits (method : Method) (count : Nat) (events : List Nat) :=
  let distinct := (PM.active (histogram count events)).length
  if distinct ≤ 1 then 0 else if method == .payload then 1
  else (List.range' 1 15).countP (fun d => distinct ≤ 2^d)

def costHeader := "file,input,window,minimum,depth,method,visits,guarded,plain,literals,commands,distances,overlaps,ltree,lbits,ctree,cbits,dtree,dbits,extra,bits,bytes,stored,trainings"

def corpus (path : String) : IO Unit := do
  let a := (← IO.FS.readBinFile path).data
  let name := (System.FilePath.mk path).fileName.getD path
  IO.println costHeader
  for w in [16,22] do
    for minimum in [3,4] do
      for depth in [1,8,32] do
        let lim := limits w minimum
        let g := Graph.indexed lim a 65536 depth
        let tokens := Graph.parse (Graph.greedy g (Graph.order lim a 65536 depth)) 0
        let counts := g.measure 0 tokens
        let ps := phrases tokens
        let packets := direct {} ps
        let overlap := (ps.filter (fun x => match x with
          | .back _ d n => d < n
          | _ => false)).length
        unless ps.flatMap Phrase.tokens == tokens && (ps.map Phrase.size).sum == a.size do
          throw <| IO.userError "grouping"
        let mut previous := none
        for method in [Method.payload,.sweep] do
          let some plan := train method {} packets | throw <| IO.userError "training"
          let bits := sizeBits w {} a.size plan packets
          let bytes := sizeBytes w {} a.size plan packets
          let l := plan.literals
          let c := plan.commands
          let d := plan.distances
          let fields := suffix (Config.params {}) packets
          let label := if method == .payload then "payload" else "sweep"
          let wire := Packed.write w {} a.size plan.books packets
          unless wire.length == bytes && bits ≤ 6116+22*a.size && bits ≤ previous.getD bits do
            throw <| IO.userError "size"
          previous := some bits
          let lit := (litEvents packets).length
          let cmd := (cmdEvents packets).length
          let dist := (distEvents packets).length
          let training := fits method 256 (litEvents packets) + fits method 704 (cmdEvents packets) +
            fits method 64 (distEvents packets)
          IO.println s!"{name},{a.size},{w},{minimum},{depth},{label},{counts.visits},{counts.guarded},{counts.standard},{lit},{cmd},{dist},{overlap},{l.book.bits.length},{l.data},{c.book.bits.length},{c.data},{d.book.bits.length},{d.data},{fields},{bits},{bytes},{Brotli.storedSize a.size},{training}"
          (← IO.getStdout).flush

def fixture : Bytes :=
  let base := (List.range 251).map UInt8.ofNat
  base ++ List.replicate 200 233 ++ base ++ [3,4,5] ++ List.replicate 60 5 ++
    base.drop 48 ++ [2,3,120]

def vectors (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  let some s := Brotli.standard | throw <| IO.userError "dictionary"
  for (conf,index) in configs.zipIdx do
    let w := 10+index%15
    let src := greedy w 3 4096 8
    let some y := prepare src (baseline w .payload conf) fixture
      | throw <| IO.userError "unavailable"
    let result := y.put w fixture.length
    unless emit w conf fixture.length y.books.books y.packets == result &&
        result.length == y.bytes w fixture.length &&
        Brotli.decompress s fixture.length result == some fixture &&
        Brotli.decompress s (fixture.length-1) result == none do
      throw <| IO.userError s!"config {index}"
    IO.FS.writeBinFile (dir / s!"p{index}.bin") ⟨fixture.toArray⟩
    IO.FS.writeBinFile (dir / s!"p{index}.br") ⟨result.toArray⟩

def oracle : IO Unit := do
  let mut tested := 0
  let mut configurations := 0
  for conf in configs do
    let p := conf.params
    for i in [16:p.alphabet] do
      let k := p.bits i
      for x in [0,(2^k)/2,2^k-1].eraseDups do
        let d := p.resolve {} i x
        let rep := numeric p d
        unless rep.code == i && rep.extra == x && decide (p.allowed rep.code) &&
            (p.distance {} i).run (rep.tail p ++ [true]) == some (d,[true]) do
          throw <| IO.userError "numeric inverse"
        tested := tested+1
    let max := ceiling p
    unless p.resolve {} (p.alphabet-1) (2^24-1) == max &&
        (numeric p (max+1)).code ≥ p.alphabet do throw <| IO.userError "endpoint"
    configurations := configurations+1
  IO.println s!"{configurations} configurations, {tested} distance triples"

structure Point where
  key : List String
  axes : List Nat

def dominates (a b : Point) : Bool :=
  a.key.head? == b.key.head? && (a.axes.zip b.axes).all (fun (x,y) => x ≤ y) && a.axes != b.axes

def frontier (file : String) : IO Unit := do
  let lines := (← IO.FS.lines file).toList.drop 1
  let mut table := #[]
  for line in lines do
    let parts := line.splitOn ","
    unless parts.length == 24 do throw <| IO.userError "column count"
    let a := parts.toArray.map (fun x => x.toNat?.getD 0)
    let window := min a[1]! (2^a[2]!-16)
    let measures := [a[21]!,a[6]!,a[7]!,a[9]!+a[10]!+a[11]!,window,a[23]!]
    table := table.push (Point.mk (parts.take 6) measures)
  let mut count := 0
  IO.println "file,input,window,minimum,depth,method,bytes,visits,guarded,events,history,trainings,frontier"
  for point in table do
    let efficient := !(table.any fun q => dominates q point)
    if efficient then count := count+1
    IO.println (String.intercalate "," (point.key ++ point.axes.map toString ++ [toString efficient]))
  IO.eprintln s!"{count} nondominated out of {table.size}"

end Study

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => Study.oracle
  | ["--vectors",dir] => Study.vectors dir
  | ["--frontier",path] => Study.frontier path
  | [file] => Study.corpus file
  | _ => throw <| IO.userError "PhraseStudy --oracle | --vectors DIR | --frontier CSV | file"
