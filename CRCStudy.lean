import RCompress.Formats.Gzip.SymbolicCopy
import RCompress.Cost.CRCEnvelope
import Std
open RCompress CRC

namespace CRCStudy

def source (count salt : Nat) : Bytes :=
  (List.range count).map fun i => UInt8.ofNat (i*31+i*i+salt*(i*7+37))

def expand (h : Bytes) (d n : Nat) : Bytes := Id.run do
  let mut a := h.toArray
  for _ in [:n] do a := a.push a[a.size-d]!
  return a.toList

/-- Use the scalar output recurrence and a byte lookup table. -/
def fixtures (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  IO.println "prefix,distance,copy,crc32,member"
  for (m,d,n) in [(1,1,3),(1,1,255),(2,2,255),(3,2,258),(14,7,8),(47,29,29),
      (258,258,258),(32768,32768,3),(65535,32768,258),(65535,17,204)] do
    let h := source m d
    let xs := expand h d n
    let some wire := Gzip.Symbolic.encode h d n | throw <| IO.userError "member"
    let k := m+n
    let crc := Gzip.Symbolic.predict h d n
    unless Gzip.decode k wire == some xs && Gzip.decode (k-1) wire == none &&
        Gzip.decode k (wire.modify (wire.length-8) (· ^^^ 1)) == none &&
        crc == CRC.checksum xs do throw <| IO.userError "member roundtrip"
    let name := s!"{m}-{d}-{n}"
    IO.FS.writeBinFile (dir / (name++".gz")) ⟨wire.toArray⟩
    IO.FS.writeBinFile (dir / (name++".bin")) ⟨xs.toArray⟩
    IO.FS.writeBinFile (dir / (name++".crc")) ⟨(Wire.little 4 crc).toArray⟩
    IO.println s!"{m},{d},{n},{crc},{wire.length}"
  for (m,d,n) in [(0,1,3),(1,0,3),(1,1,2),(1,1,259),(32769,32769,3),(65536,1,3)] do
    unless (Gzip.Symbolic.encode (source m 0) d n).isNone do throw <| IO.userError "accepted"

def basis : IO Unit := do
  let mut count := 0
  for n in [:259] do
    let m := multiplier n
    for i in [:32] do
      let x := BitVec.twoPow 32 i
      unless product m x == ticks (8*n) x do throw <| IO.userError "translation"
      count := count+1
  for n in [511,1024,65535,2^32+15,2^95+31] do
    let a := n/3
    let x := BitVec.ofNat 32 (107+n)
    unless jump (n-a) (jump a x) == jump n x do throw <| IO.userError "composition"
  IO.println s!"{count} basis translations, 5 composed jumps"

def cases : IO Unit := do
  let mut hist := Array.replicate 23 0
  let mut fs : Std.HashMap Nat (Nat × Nat) := {}
  let mut equal := #[]
  let mut distinct := 0
  let mut total := 0
  for d in [1:259] do
    let h := source (d+13) d
    let data := h.drop 13
    let a := (h.take 13).foldl CRC.update CRC.init
    let b := data.foldl CRC.update a
    let mut expected := b
    let mut buf := h.toArray
    for n in [1:259] do
      let byte := buf[buf.size-d]!
      buf := buf.push byte
      expected := CRC.update expected byte
      let part := (data.take (n%d)).foldl CRC.update a
      let f := shortFactor d n
      let want := part ^^^ product f (b ^^^ a)
      unless want == expected && f == factor d n do throw <| IO.userError s!"copy {d} {n}"
      if n ≥ 3 && d ≤ n then
        let k := work d n
        if k == naive d n then equal := equal.push (d,n)
        unless k ≤ naive d n && k ≤ 22 do throw <| IO.userError "price"
        hist := hist.modify k (·+1)
        unless fs.contains f.toNat do distinct := distinct+1
        fs := fs.insert f.toNat (d,n)
        total := total+1
  IO.eprintln s!"66564 copy cuts, {total} distance-at-most-length pairs, {distinct} coefficients, ties {equal}"
  IO.println "setup_products,pairs"
  for i in [:hist.size] do IO.println s!"{i},{hist[i]!}"

end CRCStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--basis"] => CRCStudy.basis
  | ["--cases"] => CRCStudy.cases
  | ["--vectors",dir] => CRCStudy.fixtures dir
  | _ => throw <| IO.userError "CRCStudy --basis | --cases | --vectors DIR"
