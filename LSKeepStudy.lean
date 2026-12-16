import RCompress.Formats.Brotli.Scalars.StableTags

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "width,inputs,changed,changedFollowerLeadClasses,unitChanges"
  for n in [1:5] do
    let mut changed := 0
    let mut follower := 0
    for x in [:256] do
      for k in [:256] do
        let part := ([UInt8.ofNat x,UInt8.ofNat k,UInt8.ofNat (255-k),UInt8.ofNat (3*k)]).take n
        let out := move (131*k+1) part
        unless out.length == n && lead (out.headD 0) == lead (part.headD 0) do
          throw <| IO.userError "extent"
        if part != out then changed := changed+1
        if (part.drop 1).map lead != (out.drop 1).map lead then follower := follower+1
    IO.println s!"{n},65536,{changed},{follower},0"
