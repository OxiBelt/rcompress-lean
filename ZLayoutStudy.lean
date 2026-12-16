import RCompress.Formats.Zstd.Joint.LayoutFacts

open RCompress LZ Wave Zstd Zstd.Joined Stored Compact

def main : IO Unit := do
  IO.println "case,n,paths,suffixes,raw,last,earlier,full_budget"
  let data := [([] : Bytes),[0,1,0,1,0,0,1,0],List.replicate 9 0,
    (List.range 15).map (fun i => UInt8.ofNat (i%4))]
  for (v,id) in data.zipIdx do
    let paths := LZ.enumerate Group.limits [] v
    let mut raw := 0
    let mut last := 0
    let mut earlier := 0
    let mut tight := 0
    for ts in paths do
      for k in [:ts.length+1] do
        let i := ((ts.take k).map Token.size).sum
        let tail := ts.drop k
        let l := (Group.pool tail).length
        let c := count tail
        unless i+l+3*c ≤ v.length do throw <| IO.userError "length"
        if i+l+3*c = v.length then tight := tight+1
        match (account tail).1 with
        | .raw =>
          unless c == 0 do throw <| IO.userError "raw"
          raw := raw+1
        | .pending a b n endFlag =>
          unless a < 4 && b < 3 && n ≤ l && c != 0 && endFlag == (c == 1) do
            throw <| IO.userError "shape"
          if endFlag then
            unless a == 0 do throw <| IO.userError "last field"
            last := last+1
          else earlier := earlier+1
    IO.println s!"{id},{v.length},{paths.length},{raw+last+earlier},{raw},{last},{earlier},{tight}"
