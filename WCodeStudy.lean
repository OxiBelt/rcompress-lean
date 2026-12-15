import RCompress.Algorithms.Waves.LagAlphabet

open RCompress RCompress.LZ.Wave.Local
namespace WCodeStudy

def trial (w j : Nat) : IO Unit := do
  let values := (List.range (w+1)).drop (min w (2^j))
  let ages := (List.range (w+1)).filter (fun d => decide (uses w j d))
  let functions := (values.map fun x => ages.map fun d => min w (d+x)).eraseDups
  let words := (values.map fun x => (Code.save w j x).toNat).eraseDups
  let k := Code.bits w j
  let mut checks := 0
  for x in values do
    let code := Code.save w j x
    for d in ages do
      unless min w (d+Code.load code) == min w (d+x) do throw <| IO.userError "answer"
      checks := checks+1
  for v in [:2^k] do
    let c : Code.Word w j := BitVec.ofNat _ v
    unless Code.checked c == words.contains v do throw <| IO.userError "external"
  unless functions.length == words.length && functions.length == Code.bound w j+1 &&
      functions.length ≤ 2^k && (k == 0 || 2^(k-1) < functions.length) do
    throw <| IO.userError "alphabet"
  IO.println s!"{w},{j},{values.length},{ages.length},{functions.length},{k},{horizon w j},{k*horizon w j},{checks}"

end WCodeStudy

def main : IO Unit := do
  IO.println "width,level,raw_distances,useful_ages,functions,bits,slots,payload_bits,queries"
  for w in [0,1,2,3,4,5,7,8,9,12,15,16,17,24,32,40,47,48,63,64,65,127,128,255,256] do
    for j in [:9] do WCodeStudy.trial w j
