import Checks.Common

namespace Checks
open RCompress Zstd Huffman Fields

private def checkBook (b : Book) : IO Unit := do
  let raw := Forward.table b
  let independent := standalone b
  let ranks := share b
  let packed := dense b
  let chosen := plan b
  verify "layout accounting" (independent.size == independentSize b &&
    ranks.letters.size + 2*ranks.directory.size == sharedSize b &&
    packed.size == variableSize b && packed.stride.toNat ≤ 8 &&
    chosen.size == min packed.size (min (sharedSize b) independent.size) && chosen.size ≤ 278)
  for i in [:260] do
    let f := PrefixCode.Numerals.lookup raw i
    verify "all entry layouts" (f == fieldAt independent i && f == ranks.field i &&
      f == packed.field i && f == chosen.lookup i)
  let input := ((List.range b.widths.length).filter (fun i =>
      0 < PrefixCode.width b.widths i)).map UInt8.ofNat
  for four in [true,false] do
    let ticket := Forward.exactTicket b input four
    let exact := ticket.write raw input
    for p in [Plan.regular (.independent independent),.regular (.directory ranks),
        .packed packed,chosen] do
      verify "packed stream bytes" (p.write input ticket == exact)

def fieldLayouts : IO Unit := do
  for i in [:1269] do
    let r := expand i
    verify "ordinal inverse" (rank r == i && r.data < limit r.size &&
      Fields.decode (Fields.encode r) == r)
  let mut total := 1
  for w in [1:12] do
    let lens := witness w
    let desc := Dyadic.send (Training.spell lens w)
    let some (b,[]) := readBook desc | throw <| IO.userError "unreadable endpoint"
    verify "actual depth" (b.widths == lens && b.depth == w)
    let compiled := Forward.table b
    for i in [:limit w] do
      verify "attained entry" (PrefixCode.Numerals.lookup compiled i == ⟨i,w⟩)
      total := total + 1
    checkBook b
  verify "missing slot" (total == 1269 && (plan tall).size == 278 &&
    (plan (Training.book [0,255])).size == 68)
  for size in [2,3,4,5,7,8,9,15,16,17,31,32,33,63,64,65,127,128,129,255,256] do
    for last in [size-1,255] do
      let xs := ((List.range (size-1)) ++ [last]).map UInt8.ofNat
      checkBook (Training.book xs)
  IO.println "All 1269 universal entries, actual witness trees, packed boundaries and streams passed"

end Checks
