import RCompress.Formats.Gzip.HeaderStates

open RCompress Wire Gzip Gzip.Resume.Language

namespace CReadStudy

def test (xs : Bytes) : IO Nat := do
  let out := reader.feed reader.start xs
  unless Scanner.finish out == (readHeader xs).map (fun v => ((),v.2)) do
    throw <| IO.userError "shape"
  let mut count := 0
  for i in [:xs.length+1] do
    let pre := xs.take i
    unless check xs i == out && reader.read pre == (readHeader pre).map (fun v => ((),v.2)) &&
        reader.calls reader.start pre + (reader.feed reader.start pre).2.length == i do
      throw <| IO.userError "cut"
    count := count+1
  return count

def trial (n : Nat) : IO Unit := do
  let h := Experiments.OptionalHeaders.metadata n false
  let tail : Bytes := [76,92,0,0,17]
  let all := h.bytes ++ tail
  let ok ← test all
  let short ← test h.bytes.dropLast
  let mut crc := 0
  if h.base.flag 1 then
    for i in [h.core.length:h.bytes.length] do
      crc := crc + (← test (all.modify i (· ^^^ 4)))
  let mut rejected := 0
  for i in [1:8] do rejected := rejected + (← test (all.set 3 (UInt8.ofNat (i*32+n))))
  IO.println s!"{n},{all.length},{ok},{short},{crc},{rejected}"

end CReadStudy

def main : IO Unit := do
  IO.println "flags,bytes,valid,short,bad_checksum,bad_flags"
  for n in [:32] do CReadStudy.trial n
