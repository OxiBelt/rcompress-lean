import RCompress.Formats.Zstd.Reverse.DeferredWidth

open RCompress LZ Zstd Backward Backward.Deferred

def main : IO Unit := do
  IO.println "cap,space,tries,accepted,rejected,wrong_size"
  for d in [0,1,2,3,4,5,6,7,131071] do
    let ids := if d < 8 then List.range (space d) else
      [0,1,2^17-1,2^17,2^50,2^55,2^56-1,code d (.three 1 d (d-1) true true true true true)]
    let mut accepted := 0
    let mut short := 0
    for i in ids do
      let bytes := Wire.little 7 i
      if let some p := Deferred.read d bytes then
        unless decide p.Valid && decide (p.Fits d) && code d p == i do
          throw <| IO.userError "canonical"
        accepted := accepted+1
      unless (Deferred.read d (bytes.take 6)).isNone && (Deferred.read d (0::bytes)).isNone do
        throw <| IO.userError "length"
      short := short+2
    IO.println s!"{d},{space d},{ids.length},{accepted},{ids.length-accepted},{short}"
