import Checks.Common

namespace Checks
open RCompress Wire Zstd Huffman Huffman.Forward

def forwardLanes : IO Unit := do
  let mut checks := 0
  for k in [:8] do
    for prior in [:2^k] do
      let s : Descending := ⟨⟨prior,k⟩,[92,37]⟩
      for w in [:12] do
        for v in [:min 256 (2^w)] do
          let r : Reservoir := ⟨v,w⟩
          let scalar := s.prepend r
          verify "all packed states" (s.sliced r == scalar && s.packed (Descending.narrow r) == scalar &&
            scalar.rest.size == (k+w)%8 && scalar.output.length == 2+(k+w)/8)
          checks := checks+1
  verify "enumeration" (checks == 326145)
  let incomplete : Book := ⟨[11],11,by decide⟩
  verify "absent guard" (!decide (Compact incomplete) &&
    (field (table incomplete) 0).data == 2047)
  let empty : Bytes := []
  let source : Bytes := [10,5]
  for (book,xs) in [(corner,source),(Training.flat,(List.range 256).map UInt8.ofNat),
      (incomplete,List.replicate 17 0),(corner,empty)] do
    let t := table book
    for j in [:256] do
      let x := UInt8.ofNat j
      let letter := field t x
      verify "compiled numeral" (letter.bits == (book.alphabet.word j).reverse)
    for four in [false,true] do
      let p := exactTicket book xs four
      let reference := Literals.packStreams book four xs
      verify "wide or packed" (encode book xs p == reference && reference.length == p.bytes)
  for n in [:70] do
    let xs := (List.range n).map fun i => UInt8.ofNat (i%12)
    let q := exactTicket corner xs true
    let .four a b c d := q | throw <| IO.userError "lane ticket"
    let loads := rounds (pushByte (byteTable corner)) (chunk n) (seed xs a b c d)
    verify "mask and phase" (loads.sum == n && loads.length == (n+3)/4 &&
      loads.all (· ≤ 4) && encode corner xs q == parallel (table corner) xs a b c d)
  let xs := (List.range 3073).map fun i => UInt8.ofNat ((i*39+i/2)%23)
  for src in [Group.identity,Group.greedy 256 16] do
    for n in [1,31,1023,1024,131072] do
      let width := if n == 1 then xs.take 10 else xs
      let f := Group.frame (Group.withTrees Forward.scheme src) n width
      let g := Group.frame (Group.withTrees Literals.trained src) n width
      verify "frame identity" (f == g && Zstd.decode http width.length f == some width)
  IO.println s!"{checks} byte-lane transitions, all lane tail lengths and identical frames passed"

end Checks
