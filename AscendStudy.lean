import RCompress.Cost.ForwardPrice
import RCompress.Algorithms.Demand.DemandBoth
import RCompress.Algorithms.HashGreedy
import RCompress.Algorithms.AdlerBatch
import RCompress.Formats.Deflate.Tables
open RCompress LZ LZ.Demand

namespace AscendStudy

def compare (p : Limits) (h xs : Bytes) (ts : List Token) (every : Bool) : IO Unit := do
  let n := xs.length
  let x := CRC.digest4 xs
  let y := Adler.checksum xs
  let u := bothUpdates crcOps (Adler.emitter false)
  let r := bothModes reflected paired
  let z := (CRC.init,Adler.start)
  let a := forward p u r z h n ts
  let b := phased p u r z h n ts
  unless a == b && a.map Summary.project == some (n,x,y) do
    throw <| IO.userError "combined"
  if every then
    for policy in [Policy.fetch,.serial,.parallel] do
      let actual := forward p crcOps policy.mode CRC.init h n ts
      unless (actual.map Summary.crc == some x) && actual == run p crcOps policy.mode CRC.init h n ts do
        throw <| IO.userError "crc"
    for flag in [false,true] do
      let actual := forward p (Adler.emitter false) (sumMode flag) Adler.start h n ts
      unless (actual.map Summary.adler == some y) &&
          actual == run p (Adler.emitter false) (sumMode flag) Adler.start h n ts do
        throw <| IO.userError "adler"

def seed (n : Nat) : Bytes :=
  (List.range n).map fun i => UInt8.ofNat (n+31*i+i*i/7)

def expand (h : Bytes) (ts : List Token) : Bytes := Id.run do
  let mut buf := h.toArray
  for t in ts do
    match t with
    | .lit b => buf := buf.push b
    | .copy d n => for _ in [:n] do buf := buf.push buf[buf.size-d]!
  return (buf.extract h.length buf.size).toList

def stress : IO Unit := do
  let mut light := 0
  let mut batch := 0
  for w in [1:17] do
    for l in [3:13] do
      let h := seed (w+4)
      for d in [1:w+1] do
        let ts := [Token.copy d l, .copy 1 3, .lit 7, .copy w l, .copy (min 2 w) 3]
        compare ⟨w,3,l⟩ h (expand h ts) ts true
        if 2*l ≤ w+1 then light := light+1 else batch := batch+1
  for d in [1,3,4,258,259,32511,32512,32513,32767,32768] do
    let h := seed 32768
    let ts := [Token.copy d 258,.copy 1 3,.copy d 257,.copy 2 4]
    compare Deflate.limits h (expand h ts) ts true
  IO.println s!"{light} ascending cases, {batch} fallback cases, 10 full windows"

def report (path : String) (h xs : Bytes) (ts : List Token) : IO Unit := do
  compare Deflate.limits h xs ts false
  let n := xs.length
  let b := h.length
  let some (stop,tags) := scan Deflate.limits (b+n) b ts [] | throw <| IO.userError "shape"
  for cap in [0,2,4] do
    let gs := group cap tags (last stop)
    let mut saved := 0
    let mut peak := 0
    let mut raw := 0
    let mut jobs := 0
    for q in gs.groups do
      unless !q.isEmpty do throw <| IO.userError "skipped token"
      let k := q.length
      peak := max peak k
      let some first := q.head? | throw <| IO.userError "empty"
      let held := source first.base first.token
      saved := saved+1
      let mut prev := 0
      for j in q.reverse do
        unless j.count > prev && j.base == first.base && j.token == first.token do
          throw <| IO.userError "out of order"
        prev := j.count
        jobs := jobs+1
        for addr in j.needs cap do
          raw := raw+1
          if addr != held then saved := saved+1
    unless saved == expense cap gs.groups && saved+jobs == raw+ts.length do
      throw <| IO.userError "price"
    IO.println s!"{path},{n},{ts.length},{cap},{jobs},{peak},{raw},{saved},{raw-saved}"
  (← IO.getStdout).flush

end AscendStudy

def main (args : List String) : IO Unit := do
  if args == ["--stress"] then AscendStudy.stress
  else
    IO.println "input,n,tokens,recovery,jobs,max_group,baseline_reads,ascending_reads,saved"
    if args.isEmpty then
      for d in [1,4,16,17,258,259,32768] do
        let l := if d < 200 then 16 else 258
        let h := AscendStudy.seed d
        let ts := List.replicate (2*l) (Token.copy d l)
        AscendStudy.report s!"l{l}-d{d}" h (AscendStudy.expand h ts) ts
    for path in args do
      let xs := (← IO.FS.readBinFile path).toList
      AscendStudy.report ((System.FilePath.mk path).fileName.getD path) [] xs
        (Graph.encode Deflate.limits 65536 16 [] xs)
