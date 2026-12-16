import RCompress.Formats.Zstd.Joint.GroupRank

open RCompress Zstd Zstd.Joined.Stored.Compact.Layout

def main : IO Unit := do
  IO.println "length,groups,capacity,checks"
  for a in [:6] do
    let mut stamps := 0
    let mut space := 0
    for x in [:a] do
      for y in [:a] do
        for z in [:a] do
          let b : Fields := ⟨a,x+1,y+1,z+1⟩
          for i in [:b.volume] do
            let v := b.decode i
            unless decide (v.Fits b) && b.rank v == i do throw <| IO.userError "rank"
            stamps := stamps+1
          space := space+b.volume
    IO.println s!"{a},{a^3},{space},{stamps}"
  for w in [1,64,128,129,4096] do
    let mut stamps := 0
    let mut space := 0
    for g in [:groups w] do
      let b := bounds w g
      space := space+b.volume
      for i in [0,1,b.volume/2,b.volume-1] do
        let v := b.decode i
        unless decide (v.Fits b) && b.rank v == i do throw <| IO.userError "field"
        stamps := stamps+1
    IO.println s!"{w},{groups w},{space},{stamps}"
