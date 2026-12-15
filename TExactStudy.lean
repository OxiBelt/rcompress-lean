import RCompress.Formats.Container.TileExact

open RCompress RCompress.Container Tiles Density

open Tiles Density
def frac (m n : Nat) : List Nat :=
  if _h : n = 0 then [] else m/n :: frac n (m%n)
termination_by n
decreasing_by exact Nat.mod_lt m (Nat.pos_of_ne_zero _h)
def options : List (Nat × Nat) := Id.run do
  let mut a0 := 0
  let mut b0 := 1
  let mut a1 := 1
  let mut b1 := 0
  let mut out := []
  for t in frac lowerRate stride do
    let a := t*a1+a0
    let b := t*b1+b0
    a0 := a1
    a1 := a
    b0 := b1
    b1 := b
    if b.log2 ≥ 57 && b.log2 ≤ 70 then out := (a,b)::out
  return out

def applies (pair : Nat × Nat) : Bool :=
  let (a,b) := pair
  let c := b*biasHi/stride
  [0,2^63-1].all fun n =>
    b*upperRate*n + b*2 + c*stride ≤ a*stride*n + b*biasLo &&
      a*stride*n + b*biasHi < b*lowerRate*n + (c+1)*stride

def sample (label : String) (xs : List Nat) : IO Unit := do
  let mut widest := 0
  let mut nOK := 0
  let mut extra := 0
  let mut short := 0
  for n in xs do
    let got := (Density.word (BitVec.ofNat 64 n)).map BitVec.toNat
    if n ≥ 2^63 then
      unless got.isNone do throw <| IO.userError "extent"
      continue
    let w := fast n
    unless got == some w do throw <| IO.userError "register"
    if n ≤ 65536 then
      let a := (Row.power n).total
      let expected := if a == 1 then 0 else (a-1).log2+1
      unless expected == w do throw <| IO.userError "exact count"
    else
      let z := Interval.atSize 208 n
      unless z.low.total > 0 && z.floor+1 == w &&
          z.high.total.log2+z.exponent+1 == w do throw <| IO.userError "enclosure"
    if (6557026941221840936*n-421483121694705298)/10468093703335306837 != w then
      short := short+1
    nOK := nOK+1
    widest := max widest w
    extra := extra+(estimate n-w)
  IO.println s!"{label},{xs.length},{nOK},{widest},{extra},{short}"

def main : IO Unit := do
  let some (a,b) := options.reverse.find? applies | throw <| IO.userError "rational"
  unless a == 6557026941221840936 && b == 10468093703335306837 &&
      b*biasHi/stride+1-b == 421483121694705298 do throw <| IO.userError "candidate"
  IO.println "sample,cases,in_range,max_bits,coarse_excess,short_corrections"
  sample "exceptional" (List.range 4)
  sample "short" (List.range' 4 459)
  sample "general" (List.range' 463 4096)
  sample "powers" ((List.range' 13 51).flatMap fun k => [2^k-1,2^k,2^k+1])
  sample "room" (List.range' 2635249153387078784 16)
  sample "large" ((List.range 128).map fun k => 2^63-1-k)
  sample "guard" [2^63,2^63+1,2^64-1]
