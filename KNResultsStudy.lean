import RCompress.Formats.Deflate.Coupled.WindowStudy

open RCompress Deflate Deflate.Coupled Deflate.Coupled.Nibble

structure Point where
  method : String
  wire : Bytes
  steps : Nat
  firstBits : Nat
  data : Nat

def dominates (x y : Point) : Bool :=
  x.wire.length ≤ y.wire.length && x.steps ≤ y.steps && x.firstBits ≤ y.firstBits &&
    x.data ≤ y.data && (x.wire.length < y.wire.length || x.steps < y.steps ||
      x.firstBits < y.firstBits || x.data < y.data)

def measureCase (name : String) (xs : Bytes) : IO Unit := do
  let n := xs.length
  let mut points : List Point := [
    ⟨"stored",Deflate.store xs,n,48,0⟩,
    ⟨"fixed",Nibble.fixed xs,n+1,3+symbolWidth (xs.headD 0).toNat,0⟩]
  if let some a := Nibble.choose xs then
    let v := (Nibble.store a xs).toList
    points := ⟨"pairs",v,n/2+1,8*((tier a).bytes+1),Packed.image.size⟩::points
  if xs == Nibble.run then
    points := ⟨"fixed_match",matchBytes,261,11,0⟩::points
  for p in points do
    unless Nibble.strict .two n p.wire == some xs do throw <| IO.userError "workload"
    let kept := !(points.any (fun q => dominates q p))
    IO.println s!"{name},{n},{p.method},{p.wire.length},{p.steps},{p.firstBits},{p.data},{kept}"

def main : IO Unit := do
  IO.println "workload,input,writer,wire,scalar_steps,first_bits,table_bytes,pareto"
  measureCase "one" [0]
  measureCase "small" [108,109,110,111,112,113,114,115,116,117,118,119,120,121,122]
  measureCase "digits" "3141592653589793238462643383279502884197169399375105820974944592".toUTF8.data.toList
  for a in [0,48,104,139,151,241] do
    let xs := (List.range 300).map (fun i => UInt8.ofNat (a+((7*i+i/9)%15)))
    measureCase s!"range{a}" xs
    measureCase s!"outlier{a}" (xs++[UInt8.ofNat ((a+40)%256)])
  measureCase "overlap" Nibble.run
  measureCase "broad" ((List.range 256).map UInt8.ofNat)
