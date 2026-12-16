import RCompress.Formats.Deflate.Coupled.NibbleScan

open RCompress Deflate.Coupled.Nibble

def main : IO Unit := do
  IO.println "pairs,limit,marker,inspected,success,appended,preserved"
  for n in [0,1,2,5,16,31,64,257,1024] do
    for k in [0,1,2,3,2*n-1,2*n,2*n+1,2*n+2] do
      for endCode in [0,1,2] do
        let last := if endCode == 0 then [fuse 15 6,7] else
          if endCode == 1 then [fuse 3 15,8] else []
        let s := List.replicate n (fuse 4 6) ++ last
        let count := inspected k s
        let decoded := scanInto 48 k #[88,99] s
        unless count ≤ min s.length (k/2+1) &&
            decoded.isSome == (endCode < 2 && k ≥ 2*n+endCode) do
          throw <| IO.userError "limit"
        if let some (dst,rest) := decoded then
          unless dst.size-2 == 2*n+endCode && dst.size ≤ k+2 && rest.length == 1 do
            throw <| IO.userError "extent"
          IO.println s!"{n},{k},{endCode},{count},true,{dst.size-2},{rest.length}"
        else IO.println s!"{n},{k},{endCode},{count},false,-,-"
