import RCompress.Cost.CheapRoom
import RCompress.Experiments.SharpDebit
import RCompress.Formats.Deflate.Wrapped

open RCompress Wire Deflate LZ

namespace DebitStudy

def distance (e : Nat) := if e == 0 then 1 else 2^(e+1)+1

def sequence (lo hi copies width : Nat) :=
  List.replicate lo (Token.lit 0) ++ List.replicate hi (.lit 255) ++
    (if copies == 0 then [] else .copy (distance width) 3 :: List.replicate (copies-1) (.copy 1 3))

def casesByCount : IO Unit := do
  let mut total := 0
  let mut yes := 0
  for n in [:14] do
    for lo in [:n+1] do
      for hi in [:n-lo+1] do
        let m := n-lo-hi
        for extra in [:(if m == 0 then 1 else 8)] do
          let ts := sequence lo hi m extra
          let fixed := (fixedBlock true ts).length
          unless fixed == 10+8*lo+9*hi+12*m+extra do throw <| IO.userError "prices"
          for pos in [:8] do
            let pass := Screen.quick pos ts
            let q := Screen.measure pos ts
            let stops := n ≤ 8 || (n == 9 && lo+hi > 0) ||
              7*lo+8*hi+10*m ≤ 80+(pos+fixed+7)%8
            unless pass == stops && pass == Screen.test pos ts && pass == Screen.probe pos ts &&
                q.yes == pass && (n > 12 || q.slot < 1976) do throw <| IO.userError "classification"
            total := total+1
            if pass then yes := yes+1
  IO.println s!"{total} phase cases, {yes} accepted"

def sample (c : Cutoff.Case) (k : Nat) :=
  match c with
  | .seed => List.replicate k (Token.copy 1 3)
  | .free => Token.lit 255 :: List.replicate k (.copy 1 3)
  | .bytes => List.replicate k (Token.lit 255)

def compare : IO Unit := do
  let mut cases := 0
  let mut wires := 0
  let mut delayed := 0
  let mut wins := 0
  for c in Cutoff.casesList do
    let b := Cutoff.book c
    for k in [:14] do
      let ts := sample c k
      let some xs := LZ.decode limits (Cutoff.history c) ts | throw <| IO.userError "trace"
      let bodyBits := true::false::true::(Cutoff.header c ++ body b.ll b.dd ts)
      unless Deflate.readStream .complete 32768 (Cutoff.history c) xs.length (pack bodyBits)
          == some (xs,[]) do throw <| IO.userError "reader"
      for phase in [:8] do
        let fixed := (phase+(fixedBlock true ts).length+7)/8
        let dyn := (phase+bodyBits.length+7)/8
        if Screen.quick phase ts then
          if dyn < fixed then throw <| IO.userError "false positive"
        else if dyn < fixed then wins := wins+1
        else
          unless c == .bytes && k == 11 && phase == 3 && fixed == dyn do
            throw <| IO.userError "unexplained miss"
          delayed := delayed+1
        cases := cases+1
      let out := Screen.writer xs ts
      unless out == Training.pick xs ts &&
          Deflate.readStream .complete 32768 (Cutoff.history c) xs.length out == some (xs,[]) do
        throw <| IO.userError "write"
      wires := wires+1
  IO.println s!"{cases} aligned prices, {wins} dynamic wins, {delayed} unpruned tie, {wires} identical outputs"

def save (dir : System.FilePath) (name : String) (data : Bytes) :=
  IO.FS.writeBinFile (dir / name) ⟨data.toArray⟩

def boundaries (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  IO.println "case,tokens,history,output,fixed_bits,dynamic_bits,fixed_bytes,dynamic_bytes"
  for c in Cutoff.casesList do
    let input := Cutoff.plain c
    let h := Cutoff.history c
    let t := Cutoff.tokens c
    let f := Cutoff.fixed c
    let d := Cutoff.adaptive c
    let a := pack f
    let b := pack d
    let n := toString t.length
    unless a.length == b.length+1 && !(Screen.quick 0 t) do throw <| IO.userError "cut"
    save dir (n++".bin") input
    for (name,raw) in [("fixed",a),("dynamic",b)] do
      let key := n++"-"++name
      if h.isEmpty then save dir (key++".gz") (Gzip.wrap {} input raw)
      else
        save dir (key++".zz") (Zlib.wrap (some h) 2 input raw)
        save dir (key++".dict") h
    let label := match c with
      | .seed => "preset"
      | .free => "fresh"
      | .bytes => "literals"
    IO.println s!"{label},{n},{h.length},{input.length},{f.length},{d.length},{a.length},{b.length}"

def corpus (path : String) : IO Unit := do
  let data ← IO.FS.readBinFile path
  let file := (System.FilePath.mk path).fileName.getD path
  for size in [8,9,10,11,12,13,16,24,32,64] do
    let mut tiny := 0
    let mut ninth := 0
    let mut bits := 0
    let mut rounded := 0
    let mut calls := 0
    for i in [:32] do
      let start := i*(data.size-size)/31
      let xs := (data.extract start (start+size)).toList
      let ts := Graph.encode limits 128 8 [] xs
      let yes := Screen.quick 0 ts
      unless yes == Screen.test 0 ts do throw <| IO.userError "reference"
      if (ts.length ≤ 9 || Screen.credit ts ≤ 80) && !yes then
        throw <| IO.userError "omitted bound"
      if ts.length ≤ 8 then tiny := tiny+1
      else if ts.length == 9 then ninth := ninth+1
      else if Screen.credit ts ≤ 80 then bits := bits+1
      else if yes then rounded := rounded+1
      else calls := calls+1
    IO.println s!"{file},{size},{tiny},{ninth},{bits},{rounded},{calls}"

end DebitStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => DebitStudy.casesByCount *> DebitStudy.compare
  | ["--vectors",dir] => DebitStudy.boundaries dir
  | paths =>
    IO.println "case,size,up_to_eight,nine,later_bits,later_bytes,remaining"
    for path in paths do DebitStudy.corpus path
