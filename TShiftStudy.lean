import RCompress.Formats.Container.TileShift

open RCompress RCompress.Container Tiles.Density

def candidates (r : Nat) := Id.run do
  let a := 6557026941221840936
  let b := 10468093703335306837
  let d := 421483121694705298
  let s := 2^r
  let cap := 2^63-1
  let mut xs := []
  for x in [a*s/b,a*s/b+1] do
    if (a*s-x*b)*cap > d*s then continue
    let y := (d*s-(a*s-x*b)*cap)/b
    if ([0,cap].all fun n => (a*n*s+y*b ≤ x*n*b+d*s && x*n*b+d*s < a*n*s+y*b+s)) then
      xs := (r,x,y,x/2^64,x%2^64,y/2^64,y%2^64)::xs
  return xs

def main : IO Unit := do
  let hits := (List.range' 64 65).flatMap candidates
  unless hits.any (fun (r,_,_,a,b,c,d) => r == 128 && a == 11554711038801587723 &&
      b == 10922590971060278126 && c == 742732296598870393 && d == 11439510227831060760) do
    throw <| IO.userError "coefficients"
  IO.println "sample,compared,valid,max_carry_bits,max_result,first_shift,candidates"
  let cases := [("early",List.range 65536),
    ("near_powers",(List.range' 16 48).flatMap fun i => List.range' (2^i-4) 9),
    ("grid",(List.range 65536).map fun i => (i*10922590971060278126+12345)%2^63),
    ("end",List.range' (2^63-4096) 8192),("invalid",[2^64-1])]
  for (label,xs) in cases do
    let mut peak := 0
    let mut high := 0
    let mut valid := 0
    for n in xs do
      let x := BitVec.ofNat 64 n
      let got := shifts x
      unless got == word x do throw <| IO.userError "quotient"
      if let some w := got then
        valid := valid+1
        high := max high w.toNat
        if n ≥ 4 then
          unless (carry x).toNat == inner n && (result x).toNat == fast n do
            throw <| IO.userError "intermediate"
          peak := max peak ((carry x).toNat.log2+1)
    IO.println s!"{label},{xs.length},{valid},{peak},{high},{hits.head?.map Prod.fst |>.getD 0},{hits.length}"
