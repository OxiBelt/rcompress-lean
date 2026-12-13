import Checks.Common

namespace Checks
open RCompress PrefixCode Deflate Deflate.Training

def lists (k : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 =>
    let tails := lists k n
    (List.range k).flatMap fun i => tails.map (i::·)

def training : IO Unit := do
  let mut candidates := 0
  for n in [:6] do
    for b in [1,2,3] do
      let all := (lists (b+1) n).filter fun ls => decide (Fits ls b)
      for ws in lists 3 n do
        if (PM.active ws).length > 2^b then continue
        let l := PM.sparse ws b
        verify "fitted support" (l.length == n && decide (Fits l b))
        for i in [:n] do
          verify "support" (decide (0 < width ws i) == decide (0 < width l i))
        let cost := PM.pathCost ws l
        for ls in all do
          if (ws.zip ls).all (fun (w,k) => w == 0 || k > 0) then
            candidates := candidates+1
            verify "sparse optimum" (cost ≤ PM.pathCost ws ls)
  IO.println s!"checked {candidates} supported code alternatives"
  for xs in [[],[65],[65,65,65,65],[0,128,255,128,255,128,255,128,255],
      (List.range 256).map UInt8.ofNat,List.replicate 2048 2] do
    let ts := (Training.shortest 256 16).tokens [] xs
    let b := train ts
    let actual := Training.raw ts
    verify "trained dynamic" (inflate xs.length actual == some xs)
    verify "trained truncation" ((inflate xs.length actual.dropLast).isNone)
    verify "valid transmitted counts" (b.literals.length ≥ 257 && b.literals.length ≤ 286 &&
      b.distances.length ≥ 1 && b.distances.length ≤ 30 && width b.literals 256 > 0)
    let bodyBits := PrefixCode.bill b.literals (left ts) +
      PrefixCode.bill b.distances (right ts) + extras ts
    verify "trained payload and wire" (bodyBits == (body b.ll b.dd ts).length &&
      actual.length == (bodyBits+(header b).length+10)/8 &&
      bodyBits ≤ (body Dynamic.dense.ll Dynamic.dense.dd ts).length)
    if xs == [] then
      verify "empty dynamic" (b.distances == [0] && actual ==
        [5,224,37,217,182,109,219,182,109,183,238,63,14,0])
  let dict := (List.range 299).map UInt8.ofNat
  let data := dict.drop 111 ++ dict
  let p := Training.shortest 512 16
  let wire := Training.zlib p (some dict) data
  verify "trained preset" (Zlib.decode (some dict) data.length wire == some data &&
    (Zlib.decode none data.length wire).isNone)
  verify "trained gzip" (Gzip.decode data.length (Training.gzip p data) == some data)
  IO.println "trained dynamic blocks, preset history and wrapper round trips passed"

end Checks
