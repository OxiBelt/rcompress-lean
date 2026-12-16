import RCompress.Formats.Zstd.Templates.StreamDecode

open RCompress Zstd Huffman Templates

def main : IO Unit := do
  IO.println "left,right,skip,bytes,exact,short_ok,truncated_ok"
  for n in [0,1,48,97] do
    let xs := (List.range n).map (fun i => UInt8.ofNat (57+i%16))
    let f := Templates.build plain Group.identity 48 xs
    for m in [0,1,32,129] do
      let ys := (List.range m).map (fun i => UInt8.ofNat (240+i%16))
      let g := Templates.build plain (Group.greedy 64 4) 64 ys
      for i in [:16] do
        let skip := [UInt8.ofNat (80+i),42,77,24,3,0,0,0,253,254,255]
        let raw := f++skip++g
        let exact := readSeriesFast http (n+m) raw
        let limited := readSeriesFast http (n+m-1) raw
        let clipped := readSeriesFast http (n+m) raw.dropLast
        unless exact == some (xs++ys) && limited.isNone == decide (n+m > 0) &&
            clipped.isNone && exact == Zstd.decode http (n+m) raw do
          throw <| IO.userError "series"
        IO.println s!"{n},{m},{i},{raw.length},{exact.isSome},{limited.isSome},{clipped.isSome}"
