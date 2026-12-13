import Checks.Common

namespace Checks
open RCompress Zstd Literals Huffman

private def agrees (a b : Option Book) :=
  a.map (fun k => (k.widths,k.depth)) == b.map (fun k => (k.widths,k.depth))

private def sectionCheck (old : Option Book) (xs : Bytes) : IO Unit := do
  let o := adaptive old xs
  let data := o.data
  let tail : Bytes := [5,10,15]
  let some (out,state,rest) := Literals.read old xs.length (data ++ tail)
    | throw <| IO.userError "lost proposal"
  verify "literal section" (data.length == o.size && data.length ≤ (store xs).length &&
    xs == out && agrees o.next state && rest == tail)
  if !xs.isEmpty then
    verify "literal bound" ((Literals.read old (xs.length-1) data).isNone)
  let b := Training.book xs
  let packed := packStreams b (layout xs.length) xs
  verify "preview" (preview b xs == some packed.length && bodyBits b xs ≤ 8*xs.length)
  if Training.varied xs then
    let raw := Training.emit b
    let some (book,rem) := readBook (raw ++ tail)
      | throw <| IO.userError "tree"
    verify "implicit highest leaf" (raw.length ≤ 108 && rem == tail &&
      book.widths == b.widths && book.depth == b.depth)
    for four in [true,false] do
      let m := raw.length + (packStreams b four xs).length
      if Encodable xs.length m four then
        verify "stream choice" (data.length ≤ (fresh b raw four xs).length)
  let alt := adaptive (some b) xs
  verify "no lost option" (alt.size ≤ (adaptive none xs).size)

def trees : IO Unit := do
  for xs in [[],[255],[0,255],[255,255,255],List.replicate 41 5,
      [1,2,3,0,9,4],(List.range 256).map UInt8.ofNat] do
    sectionCheck none xs
  let prior := Training.book [1,2,3]
  verify "support guard" ((preview prior [1,2,255,3]).isNone && (preview prior [1,2,3]).isSome)
  for n in [31,32,33,127,128,129,1022,1023,1024,1025,4095,4096,16383,16384] do
    let xs := (List.range n).map fun i => UInt8.ofNat (i%3)
    sectionCheck (some prior) xs
    let a := adaptive none xs
    let b := adaptive a.next xs
    verify "fresh then reuse" (a.data.head!.toNat % 4 == 2 && b.data.head!.toNat % 4 == 3 &&
       b.size < a.size)
  let hard : Bytes := [0,1,1] ++ List.replicate 32 2 ++ [128]
  let b := Training.book hard
  let altWidths := (b.widths.set 1 3).set 128 2
  let some (alt,[]) := readBook (Dyadic.send (Training.spell altWidths 3))
    | throw <| IO.userError "counterexample tree"
  verify "payload optimum misses" (bodyBits b hard == 42 && bodyBits alt hard == 43 &&
    (Training.emit b).length == 26 && (Training.emit alt).length == 25 &&
    (adaptive none hard).size == 35 && (fresh alt (Training.emit alt) false hard).length == 34)
  let a := (List.range 1024).map fun i => UInt8.ofNat ((i%5)*51)
  for src in [Group.identity,Group.greedy 32 8,Estimate.source 258 32 8] do
    let e := Group.withTrees trained src
    for xs in [[],hard,a ++ a ++ [77] ++ a,a.take 512 ++ List.replicate 512 2 ++ a] do
      let raw := Group.frame e 512 xs
      verify "frame profiles" (Zstd.decode http xs.length raw == some xs &&
        Zstd.decode (Group.profile .inclusive) xs.length raw == some xs &&
        raw.length ≤ (Group.frame (Group.engine src false) 512 xs).length)
  IO.println "Learned literal trees, adaptive proposals, wire regret witness and frame profiles passed"

end Checks
