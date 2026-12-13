import Checks.Common

namespace Checks
open RCompress Zstd Huffman
open RCompress.Zstd.FSE.Sparse

private def exercise (ws : List Nat) : IO Unit := do
  let suffix : Bytes := [125,254,1,0]
  let x := send true ws
  let y := send false ws
  verify "wire optimum" (x.length ≤ (Dyadic.send ws).length && x.length ≤ y.length &&
    y.length ≤ x.length+1 && x.length ≤ 108 && y.length ≤ 109)
  for raw in [x,y] do
    verify "sparse weight readback" (readWeights (raw++suffix) == some (ws,suffix) &&
      (readBook (raw++suffix)).isSome && (readWeights raw.dropLast).isNone)

def sparseFSE : IO Unit := do
  for ws in [[1],[1,1,1],List.replicate 255 1,1 :: List.replicate 254 0,Dyadic.hard] do
    exercise ws
  verify "hard dense witness" ((send true Dyadic.hard).length == 94 &&
    (send false Dyadic.hard).length == 94)
  let sample := ((List.range 73).flatMap fun i =>
      List.replicate (1+(23*i*(i+17))%65) (UInt8.ofNat (i+19))) ++ [120]
  let book := Training.book sample
  let w := weights book
  exercise w
  verify "one-byte gap" ((Training.emit book).length == 45 && (send true w).length == 41 &&
    (send false w).length == 42)
  let src := Group.identity
  for p in [false,true] do
    let bytes := Group.frame (Group.withTrees (scheme p) src) sample.length (sample ++ sample)
    verify "sparse frame and reuse" (Zstd.decode http (2*sample.length) bytes == some (sample++sample))
  IO.println "Sparse FSE direct and compressed forms, one-byte gap and fresh/reuse frames passed"

end Checks
