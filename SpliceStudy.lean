import RCompress.Formats.Deflate.SpliceJoin
import RCompress.Cost.SpliceBarrier
import RCompress.Experiments.LargeHeader
import RCompress.Formats.Gzip.Member

open RCompress Wire LZ Deflate Splice

namespace SpliceStudy

/-- Bottom-up enumeration of all positive next widths.
    Row i contains the minimum at all eight phases for length i. -/
def oracleLoads : IO Unit := do
  let mut table := #[Array.replicate 8 0]
  for n in [1:257] do
    let mut row := #[]
    for q in [:8] do
      let mut best := n+1
      for w in [1:min n (64-q)+1] do
        best := min best (1+table[n-w]![(q+w)%8]!)
      row := row.push best
    table := table.push row
  for n in [:257] do
    for q in [:8] do
      let seed := Writer.mk #[] ⟨2^q-1,q⟩
      let bits := (List.range n).map fun i => i%3 == 1
      let (out,cost) := Writer.bulk seed bits
      unless cost == table[n]![q]! && cost == Writer.loads q n &&
          out.bits == seed.bits ++ bits && out.pending.size ≤ 64 do
        throw <| IO.userError s!"phase {q}, length {n}"

def fixed (n : Nat) := Piece.fixed (body fixedLL fixedD (List.replicate n (.lit 255)))

def middle (n : Nat) :=
  [fixed n, .stored (List.replicate (padding (13+9*n)) true) [1,2,3],fixed 2]

def packed (ps : List Piece) (dark : Bool) :=
  let bs := encode 0 ps
  pack (bs++List.replicate (padding bs.length) dark)

def check (left right : List Piece) (dark : Bool) : IO Bool := do
  let a := packed left dark
  let b := packed right (!dark)
  let some x := inflate 100 a | throw <| IO.userError "left"
  let some y := inflate 100 b | throw <| IO.userError "right"
  let k := x.length+y.length
  let perform := Splice.join .complete 32768 0
  let some wire := perform k a b | throw <| IO.userError "join"
  let saved := a.length+b.length-wire.length
  unless wire == pack (encode 0 (left++right)) && saved == result left right &&
      inflate k wire == some (x++y) do throw <| IO.userError "wire"
  if k > 0 && (perform (k-1) a b).isSome then throw <| IO.userError "credit"
  unless (perform k (a++[0]) b).isNone && (perform k a (b++[0])).isNone &&
      (perform k a.dropLast b).isNone && (perform k a b.dropLast).isNone do
    throw <| IO.userError "suffix"
  return saved == 1

def oracle : IO Unit := do
  oracleLoads
  let mut count := 0
  let mut saved := 0
  for i in [:8] do
    for j in [:8] do
      for right in [[fixed j],middle j] do
        for dark in [false,true] do
          if ← check [fixed i] right dark then saved := saved+1
          count := count+1
  for wide in [false,true] do
    let b := Live.Large.tables wide
    let last := Piece.dynamic (Live.Large.header wide ++ body b.ll b.dd [])
    for i in [:8] do
      let _ ← check [fixed i] [last] false
      let _ ← check [last] (middle i) true
      count := count+2
  let used := pack (fixedBlock true [.copy 5 13])
  let good := store [1,2,3,4,5]
  unless (Splice.join .complete 32768 0 18 good used).isNone &&
      (Splice.join .complete 4 5 18 used good).isNone &&
      (Splice.join .complete 5 4 18 used good).isNone &&
      (Splice.join .complete 5 5 18 used good).isSome do
    throw <| IO.userError "history reset"
  IO.println s!"2056 packing optima, {count} payload joins, {saved} savings on 256 phase cases"

def persist (dir : System.FilePath) (key : String) (xs raw : Bytes) : IO Unit := do
  IO.FS.writeBinFile (dir / (key++".bin")) ⟨xs.toArray⟩
  IO.FS.writeBinFile (dir / (key++".gz")) ⟨(Gzip.wrap {} xs raw).toArray⟩

def packedBits (ps : List Piece) :=
  ps.foldl (fun pos a => pos+a.span pos) 0

def trial (dir : System.FilePath) (key : String) (msg a b : Bytes) : IO Unit := do
  let scan := Splice.rawRead .complete 32768 0 msg.length
  let some (p,s) := scan a | throw <| IO.userError "a"
  let some (q,t) := scan b | throw <| IO.userError "b"
  let some wire := Splice.join .complete 32768 0 msg.length a b | throw <| IO.userError key
  let all := p++q
  let u := packedBits p
  let v := lead q
  let bits := packedBits all
  let (writer,c) := drive all 0 {} 0
  let (packedWire,solo) := Splice.run all
  unless packedWire == wire && solo == Writer.loads 0 bits && s.size+t.size == msg.length && wire == writer.finish &&
      wire.length + (if saves u v then 1 else 0) == a.length + b.length &&
      solo ≤ c && c+1 ≤ solo+all.length do throw <| IO.userError "bill"
  persist dir key msg wire
  IO.println s!"{key},{msg.length},{p.length},{q.length},{a.length},{b.length},{u%8},{v%8},{wire.length},{a.length+b.length-wire.length},{c},{solo}"
  (← IO.getStdout).flush

def path (file : String) := (System.FilePath.mk file).fileName.getD "missing"
def bytes (file : String) : IO Bytes := do return (← IO.FS.readBinFile file).toList

def study (dir : System.FilePath) (args : List String) : IO Unit := do
  IO.FS.createDirAll dir
  IO.println "case,message,blocks_a,blocks_b,bytes_a,bytes_b,left_phase,lead_phase,joined,saved,per_block,fused"
  if args.isEmpty then
    for k in [0,1,2,7,64,4096] do
      let a := publish [fixed 0]
      let b := publish (List.replicate (k+1) (fixed 6))
      trial dir s!"loss-{k+1}" (List.replicate (6*(k+1)) 255) a b
    for i in [:8] do
      let a := packed [fixed i] true
      let b := packed (middle (7-i)) true
      let msg := List.replicate 7 255 ++ [1,2,3,255,255]
      trial dir s!"mixed-{i}" msg a b
    let xs := (List.range 65536).map UInt8.ofNat
    trial dir "stored" xs (packed [fixed 0] false) (store xs)
  for (x,y) in args.zip (args.rotateLeft 1) do
    let a ← bytes (x++".6.raw")
    let b ← bytes (y++".6.raw")
    let msg := (← bytes x)++(← bytes y)
    trial dir (path x++"-"++path y) msg a b

end SpliceStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => SpliceStudy.oracle
  | dir::files => SpliceStudy.study dir files
  | _ => throw <| IO.userError "SpliceStudy --oracle | DIR [FILE...]"
