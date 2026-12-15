import RCompress.Formats.Gzip.HeaderMinimum

open RCompress Gzip Gzip.Resume.Language
namespace CMinStudy

def inspect (xs : Bytes) (expected : Option Bytes) : IO Nat := do
  let answer := feed start xs
  let baseline := (readHeader xs).map (fun p => ((),p.2))
  unless baseline.map Prod.snd == expected && result answer == expected do
    throw <| IO.userError "whole"
  let mut count := 0
  for i in [:xs.length+1] do
    let (a,unread) := feed start (xs.take i)
    unless result (a,unread) == (readHeader (xs.take i)).map Prod.snd do
      throw <| IO.userError "first chunk"
    for j in [i:xs.length+1] do
      let (b,tail) := feed a (unread++(xs.drop i).take (j-i))
      unless b ≤ codebook.count+1 && feed b (tail++xs.drop j) == answer do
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

end CMinStudy

def main : IO Unit := do
  for i in [codebook.count+1,codebook.count+2,2^50-1] do
    let data := [1,2,3]
    unless feed i data == (codebook.count+1,data) do
      throw <| IO.userError "stop"
  IO.println "flags,header,valid,truncated,invalid"
  for i in [:32] do CMinStudy.casesFor i
