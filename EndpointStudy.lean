import RCompress.Algorithms.CRCParallel
import RCompress.Cost.ProbePrice
import RCompress.Algorithms.RankStore
import RCompress.Algorithms.HashGreedy
import RCompress.Formats.Deflate.Tables
open RCompress LZ

namespace EndpointStudy

def crcOps : Updates CRC.Word :=
  let p := CRC.Pivot.reach 0 258 true 4
  CRC.scheduleWith ((CRC.Pivot.pack p).hybrid p)

def check (h : Bytes) (d : Nat) : IO Nat := do
  let mut buf := h.toArray
  let mut s := CRC.run CRC.init h
  let mut y := Adler.run Adler.start h
  let getC := fun i => CRC.run CRC.init (h.take i)
  let getA := fun i => Adler.run Adler.start (h.take i)
  let mut n := 0
  for k in [1:259] do
    let b := buf[buf.size-d]!
    buf := buf.push b
    s := CRC.update s b
    y := Adler.step y b
    let q := Query.mk h.length (.copy d 258) k
    unless q.evaluate crcOps reflected getC == s &&
        q.evaluate crcOps CRC.Project.parallel getC == s &&
        q.evaluate (Adler.emitter false) paired getA == y do
      throw <| IO.userError s!"query {d} {k}"
    n := n+1
  return n

def subsets (xs : List Nat) : Bool := Id.run do
  let mut best := Array.replicate (xs.length+1) (xs.sum+1)
  for m in [:2^xs.length] do
    let chosen := xs.zipIdx.filter (fun x => m.testBit x.2)
    best := best.modify chosen.length (min ((chosen.map Prod.fst).sum))
  return (List.range (xs.length+1)).all fun i => best[i]! == Probes.price xs i

def oracle : IO Unit := do
  let mut n := 0
  for i in [:256] do
    let h := (List.range 12).map fun j => UInt8.ofNat ((i+1)*j*j+17*j+31*i)
    for d in [1:7] do n := n+(← check h d)
  for i in [:65536] do
    let x := BitVec.ofNat 32 ((i*65537+7919) % 2^32)
    unless CRC.reverseByte (CRC.update x 0) == x do throw <| IO.userError "inverse"
  let mut all := 0
  for len in [:7] do
    for i in [:5^len] do
      let xs := (List.range len).map fun j => 3+i/(5^j)%5
      unless subsets xs do throw <| IO.userError "subsets"
      all := all+1
  IO.println s!"{n} interior cuts, 65536 byte inverses, {all} selection problems"

def run (name : String) (xs : Bytes) : IO Unit := do
  let ts := Graph.encode Deflate.limits 65536 16 [] xs
  let mut levels := Array.replicate 8 0
  let mut alt := Array.replicate 5 0
  let mut pos := 0
  let mut copies := 0
  let mut full := 0
  let mut direct := 0
  let mut crc := 0
  let mut adler := 0
  let sa := (xs.scanl Adler.step Adler.start).toArray
  let sc := (xs.scanl CRC.update CRC.init).toArray
  for t in ts do
    let q := Query.mk pos t t.size
    let finish := pos+t.size
    let c := q.evaluate crcOps reflected (fun i => sc[i]!)
    unless q.evaluate crcOps CRC.Project.parallel (fun i => sc[i]!) == c do
      throw <| IO.userError "parallel"
    let a := q.evaluate (Adler.emitter false) paired (fun i => sa[i]?.getD Adler.start)
    unless sc[finish]? == some c && sa[finish]? == some a do
      throw <| IO.userError s!"prefix {pos}"
    if let .copy d n := t then
      copies := copies+1
      if n%d == 0 then full := full+1
      else if d ≤ 4 then alt := alt.modify d (·+1)
    direct := direct+(q.needs 0).length
    crc := crc+(q.needs 4).length
    adler := adler+(q.needs 2).length
    for useCRC in [false,true] do
      if let some k := q.cost? useCRC then levels := levels.modify k (·+1)
    pos := finish
  let bins := String.intercalate "," ((levels.toList.drop 3).map toString)
  let dual := String.intercalate "," ((alt.toList.drop 2).map toString)
  unless crc+alt.toList.sum == direct && pos == xs.length && direct == ts.length+2*copies-full &&
      crc+(levels.toList.drop 3).sum == direct && adler+levels[1]! == direct do
    throw <| IO.userError "account"
  IO.println s!"{name},{pos},{ts.length},{copies},{full},{direct},{crc},{adler},{bins},{levels[1]!},{dual}"

end EndpointStudy

def main (args : List String) : IO Unit := do
  if args == ["--oracle"] then EndpointStudy.oracle
  else
    IO.println "workload,length,tokens,copies,zero_remainder,baseline_reads,crc_reads,adler_reads,crc3,crc4,crc5,crc6,crc7,adler1,parallel2,parallel3,parallel4"
    if args.isEmpty then
      for d in [1,2,3,4,5,17] do
        let xs := (List.range 4099).map fun i => UInt8.ofNat (33+i%d)
        EndpointStudy.run s!"period-{d}" xs
    for path in args do
      EndpointStudy.run ((System.FilePath.mk path).fileName.getD path) (← IO.FS.readBinFile path).toList
