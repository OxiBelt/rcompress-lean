import RCompress.Formats.Deflate.Coupled.NibbleInverse

import Std.Data.HashSet
open RCompress Deflate.Coupled.Nibble
def comb (n : Nat) (s : List Nat) : List (List Nat) :=
  match s with
  | [] => if n == 0 then [[]] else []
  | x::xs => if n == 0 then [[]] else (comb (n-1) xs).map (x::·) ++ comb n xs
def main : IO Unit := do
  IO.println "loads,distinct,alternatives,first_best"
  let all := (List.finRange 242).map (fun a => (Packed.direct a).toArray)
  unless all == (List.finRange 242).map (fun a => (lead a).toArray) do
    throw <| IO.userError "bytes"
  for k in [1:5] do
    let mut hi := 0
    let mut opts := []
    for ps in comb k (List.range 11) do
      let values := all.map (fun b => ps.foldl (fun s p => s*256 + (b[p]?.getD 0).toNat) 0)
      let n := (Std.HashSet.ofList values).size
      if n > hi then
        hi := n
        opts := [ps]
      else if n == hi then opts := ps::opts
    let s := String.intercalate "+" ((opts.headD []).map toString)
    unless hi == [0,66,164,242,242][k]?.getD 0 do throw <| IO.userError "positions"
    IO.println s!"{k},{hi},{opts.length},{s}"
