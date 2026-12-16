import RCompress.Formats.Zstd.Joint.DenseCode

open RCompress Zstd Zstd.Joined.Stored Compact Layout

def main : IO Unit := do
  IO.println "width,literal_count,states,raw,final,earlier,peak_address"
  for w in [64,128,133,134] do
    for l in [0,1,31,32,33,127,128,129,4095,4096,33536,33537,131066] do
      let mut raw := 0
      let mut last := 0
      let mut early := 0
      let mut peak := 0
      for c in [0,1,2,127,128,129,32511,32512] do
        if l+3*c > 131072 then continue
        for i in [0,131072-l-3*c] do
          for u in [false,true] do
            let shape := classify u i l c
            for d in [:(if c == 0 then 1 else if c == 1 then 3 else 12)] do
              let late := if c = 0 then RCompress.Zstd.Joined.Late.raw else .pending (d/3) (d%3) l (c == 1)
              let s : Position := ⟨i,late,shape⟩
              let q := locate w s
              unless rebuild w i q == s && placeRank w q < 2^40 do
                throw <| IO.userError "rebuild"
              if c == 0 then raw := raw+1
              else if c == 1 then last := last+1
              else early := early+1
              peak := max peak (placeRank w q)
      IO.println s!"{w},{l},{raw+last+early},{raw},{last},{early},{peak}"
