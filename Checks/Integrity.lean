import Checks.Common

namespace Checks
open RCompress Envelope

def wrapperSplits {σ α τ : Type} (w : Wrapper σ α τ) (h msg : Bytes) : IO Nat := do
  let k := msg.length
  let tail : Bytes := [161,0,72,91]
  let xs := h++tail
  let mut count := 0
  for i in [:xs.length+1] do
    let more := xs.drop i
    for j in [:more.length+1] do
      let blocks := [xs.take i,[],more.take j,[],more.drop j]
      let reply := w.run k blocks
      verify "three-way framed split" (reply.extract == some (msg,0,tail))
      count := count+1
    if i < h.length then
      let .more bytes s := w.run k [h.take i] | throw <| IO.userError "truncation"
      verify "provisional prefix" (bytes == msg.take bytes.length &&
        bytes.length+Wrapper.credit s == k && bytes.length ≤ 1032*i)
  if k > 0 then verify "credit crossing" ((w.run (k-1) [h]).view == .error (.data .outputLimit))
  for pos in [h.length-4:h.length] do
    let bad := h.modify pos (· ^^^ 1)
    for offset in [pos-1,pos,pos+1] do
      verify "split trailer" ((w.run k [bad.take offset,bad.drop offset]).view == .error .trailer)
  return count

def integrity : IO Unit := do
  let sample := "piecewise-check".toUTF8.toList
  let raw := Deflate.Packed.block 64 (sample.map LZ.Token.lit)
  let member := Gzip.wrap Experiments.Wrappers.metadata sample raw
  let mut count ← wrapperSplits Gzip.Incremental.wrapper member sample
  count := count + (← wrapperSplits Gzip.Incremental.wrapper (Gzip.encode []) [])
  count := count + (← wrapperSplits Zlib.Incremental.bare (Zlib.wrap none 3 sample raw) sample)
  let v := Experiments.Wrappers.seeded
  let dictionary := Experiments.Wrappers.dictionary
  let seed := Zlib.Incremental.wrapper (some dictionary)
  count := count + (← wrapperSplits seed v Experiments.Wrappers.message)
  for d in [none,some [1,2,3]] do
    verify "wrong dictionary" (((Zlib.Incremental.wrapper d).run 123 (v.map (fun x => [x]))).view ==
      .error .header)
  let corrupt := member.modify (Experiments.Wrappers.metadata.core.length+1) (· ^^^ 1)
  verify "header hash" ((Gzip.Incremental.wrapper.run 65536 [corrupt]).view == .error .header)
  for pos in [member.length-8:member.length-4] do
    let bad := member.modify pos (· ^^^ 8)
    verify "CRC" ((Gzip.Incremental.wrapper.run 65536 (bad.map (fun x => [x]))).view == .error .trailer)
  for i in [:66] do
    let xs := List.replicate (i*199) (UInt8.ofNat (i*57))
    let pieces := [xs.take 5552,(xs.drop 5552).take 5553,xs.drop 11105]
    let g := pieces.foldl crc.update crc.init
    let z := pieces.foldl adler.update adler.init
    verify "checksum cuts" (crc.trailer g == Wire.little 4 (CRC.digest xs) ++
      Wire.little 4 (Gzip.isize xs) && adler.trailer z == Wire.big 4 (Adler.digest xs))
  let g := crc.update (CRC.init,0xffffffff) [65,66]
  verify "ISIZE wrap" (g.2 == 1)
  IO.println s!"checked {count} wrapper partitions, preset policy, checksum cuts and failures"

end Checks
