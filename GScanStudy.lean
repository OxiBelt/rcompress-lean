import RCompress.Formats.Gzip.GScanModel

open RCompress Gzip Gzip.Resume.Narrow
namespace GScanStudy

def inspect (xs : Bytes) (expected : Option Bytes) : IO Nat := do
  let answer := step empty xs
  let baseline := (readHeader xs).map (fun p => ((),p.2))
  unless baseline.map Prod.snd == expected && code.finish answer == baseline do
    throw <| IO.userError "whole"
  let mut count := 0
  for i in [:xs.length+1] do
    let (a,unread) := step empty (xs.take i)
    unless code.finish (a,unread) == (readHeader (xs.take i)).map (fun p => ((),p.2)) do
      throw <| IO.userError "first chunk"
    for j in [i:xs.length+1] do
      let (b,tail) := step a (unread++(xs.drop i).take (j-i))
      unless b.toNat ≤ numbered.count+1 && step b (tail++xs.drop j) == answer do
        throw <| IO.userError "stream"
      count := count+1
  unless 2*count == (xs.length+1)*(xs.length+2) do throw <| IO.userError "splits"
  return count

def casesFor (i : Nat) : IO Unit := do
  let h := Experiments.OptionalHeaders.metadata i false
  let ys : Bytes := [31,139,0,255,123]
  let n ← inspect (h.bytes++ys) (some ys)
  let short ← inspect (h.bytes.take (h.bytes.length-1)) none
  let mut bad := 0
  if h.base.flag 1 then
    bad ← inspect (h.bytes.set h.core.length (h.trailer.headD 0 ^^^ 1) ++ ys) none
  for high in [1:8] do
    bad := bad + (← inspect (h.bytes.set 3 (UInt8.ofNat (i+high*32)) ++ ys) none)
  IO.println s!"{i},{h.bytes.length},{n},{short},{bad}"

end GScanStudy

def main : IO Unit := do
  for i in [numbered.count+1,numbered.count+2,2^50-1] do
    let data := [1,2,3]
    unless step (BitVec.ofNat 50 i) data == (code.pack .reject,data) do
      throw <| IO.userError "stop"
  IO.println "flags,header,valid,truncated,invalid"
  for i in [:32] do GScanStudy.casesFor i
