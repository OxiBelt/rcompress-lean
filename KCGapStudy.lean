import RCompress.Formats.Deflate.Coupled.UnitGap

open RCompress LZ Deflate Deflate.Learned
def main : IO Unit := do
  IO.println "count,inputs,two_active,possible"
  for len in [257:287] do
    let mut twins := 0
    let mut ok := 0
    for i in [:256] do
      let xs := Coupled.pairVector i len
      unless xs.length == len && xs[i]? == some 1 && xs[256]? == some 1 do
        throw <| IO.userError "slots"
      if xs.count 1 == 2 then twins := twins+1
      if PrefixCode.used xs 15 = 32768 then ok := ok+1
    unless twins == 256 && ok == 256 do throw <| IO.userError "mass"
    IO.println s!"{len},256,{twins},{ok}"
