import RCompress.Algorithms.PatternProof
import RCompress.Cost.OctetWidth
import RCompress.Cost.SideCapacity

open RCompress Adler Adler.Recover

namespace OmitStudy

/-- Differences of two triples with the same sum. If the final
    components differ, swap the triples so the last difference is
    positive. With equal final components the middle one is fixed. -/
def unique (i : Nat) := Id.run do
  for dz in [1:256] do
    for shift in [:511-dz] do
      if (i*shift+256*dz)%modulus == (i*255)%modulus then return false
  return true

def cases : IO Unit := do
  let mut good := 0
  let mut failures := 0
  for k in [2:256] do
    for i in [1:k] do
      if code 17 i k (k-i) 0 i != code 17 i k 0 k 0 then throw <| IO.userError "span"
      failures := failures+1
  for i in [1:256] do
    if unique i != (i%2 == 1) then throw <| IO.userError s!"classification {i}"
    if i%2 == 0 then continue
    good := good+1
    for y in [:256] do
      for z in [:256] do
        let x := (i*43+y*17+z*3)%256
        let w := 1 + (i*y+z)%32768
        let (a,b) := code w i 256 x y z
        unless unpack w i a b == (x,y,z) do throw <| IO.userError "inverse"
  IO.println s!"{failures} short spans, {good} odd offsets, {good*65536} recovered triples"

def exhaustive : IO Unit := do
  let mut checks := 0
  for z in [:256] do
    for y in [:256] do
      for x in [:256] do
        let (a,b) := code 12345 1 256 x y z
        unless digits 12345 a b == (x,y,z) && unpack 12345 1 a b == (x,y,z) do
          throw <| IO.userError s!"{x} {y} {z}"
        checks := checks+1
  IO.println s!"{checks} special and general comparisons"

def setBytes (h : Bytes) (j i : Nat) (x y z : UInt8) :=
  put (put (put h j x) (j+i) y) (j+256) z

def vectors : IO Unit := do
  IO.println "bytes,start,gap,x,y,z,identifier,masked_id,residue,lifted"
  for (n,j) in [(257,0),(513,31),(32768,32511)] do
    let h := (List.range n).map fun i => UInt8.ofNat (i*37+i*i/7)
    for i in [1,3,129,255] do
      for (x,y,z) in [(0,0,0),(0,14,0),(0,15,0),(0,241,255),(7,241,255),(255,255,255),
          (255,0,0),(10,114,87)] do
        let xs := setBytes h j i x y z
        let id := Adler.digest xs
        let mask := (Pattern.wide j i).mask xs
        for pattern in [Pattern.plain,.single j,.adjacent j,.wide j i] do
          unless pattern.patch (pattern.mask xs) id == xs do throw <| IO.userError "layout"
        let w := j+1
        let m := missing mask id
        let base := difference m.b (w*m.a%modulus)
        let result := liftOdd i m.a base
        unless result == i*y.toNat+256*z.toNat do throw <| IO.userError "carry"
        IO.println s!"{n},{j},{i},{x},{y},{z},{id},{Adler.digest mask},{base},{result}"

end OmitStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => OmitStudy.cases
  | ["--full"] => OmitStudy.exhaustive
  | ["--vectors"] => OmitStudy.vectors
  | _ => throw <| IO.userError "OmitStudy --oracle | --full | --vectors"
