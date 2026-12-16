import RCompress.Formats.Deflate.Coupled.TwoLeaves

open RCompress PrefixCode

def main : IO Unit := do
  IO.println "limit,triples,live,one_bit_pairs,minimum_pair"
  for cap in [2:16] do
    let mut total := 0
    let mut live := 0
    let mut pairs := 0
    let mut minimum := cap*2
    for x in [1:cap+1] do
      for y in [1:cap+1] do
        for z in [:cap+1] do
          if !decide (Fits [x,y,z] cap) then continue
          total := total+1
          if x == 1 && y == 1 then
            unless z == 0 do throw <| IO.userError "exhausted"
            pairs := pairs+1
          if z > 0 then
            minimum := min minimum (x+y)
            live := live+1
    unless minimum == 3 && pairs == 1 do throw <| IO.userError "pair"
    IO.println s!"{cap},{total},{live},{pairs},{minimum}"
