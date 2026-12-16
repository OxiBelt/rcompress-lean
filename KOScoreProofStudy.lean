import RCompress.Formats.Zstd.Huffman.Reduction.EndpointOracle

open RCompress Zstd Huffman Alternating Reduction
def main : IO Unit := do
  IO.println "band,first,last,minimum,advertised,all_equal"
  unless endpoints do throw <| IO.userError "price witness"
  for j in List.finRange 10 do
    let lo := beginAt j
    let hi := stop j
    let matchesAll := (List.finRange 241).all (fun a =>
      group a != j || (fastHeader a).length == price a && price a == expected j)
    unless matchesAll do throw <| IO.userError "band"
    IO.println s!"{j.val},{lo.val},{hi.val},{price lo},{expected j},{matchesAll}"
