import RCompress.Formats.Container.MaximumSavings

open RCompress RCompress.Container RCompress.Container.Stream Pressure Pressure.Fill
namespace KSharpStudy

def sample (s : Brotli.Standard) (n : Nat) : IO Unit := do
  let xs := wire .main n
  let some _ := Extraction.decode {} s 0 n [xs] | throw <| IO.userError "witness"
  let x := old {} s 0 n xs
  let y := charged false {} s 0 n xs
  let z := cost {} s 0 n xs
  let m := weight n
  let k := pos n
  let before := xs.take k
  let middle := xs.take (k+n+8)
  unless x == m+n+8 && y == m+(n-1) && z == m &&
      old {} s 0 n before == m && cost {} s 0 n before == m &&
      old {} s 0 n middle == x && charged false {} s 0 n middle == y do
    throw <| IO.userError "cut maxima"
  IO.println s!"{n},{later n+1},{xs.length},{x},{y},{z},{x-z},{k},{k+n+8}"

end KSharpStudy

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "tables"
  IO.println "cap,rows,wire,pocket,fixed,packed,total_gain,headers_at,last_body_cut"
  for n in [8:257] do KSharpStudy.sample s n
  for n in [511,512,513,670,671,672,1024,2048,4096] do KSharpStudy.sample s n
