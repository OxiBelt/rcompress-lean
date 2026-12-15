import RCompress.Formats.Deflate.JointBandLimit

open RCompress LZ LZ.Wave Joint Deflate Deflate.JointFixed

def main : IO Unit := do
  for i in [1:32769] do
    unless extra i == distance i do throw <| IO.userError "band"
  IO.println "width,limit,near_keys,far_key,small_peak"
  for w in [1,2,3,4,5,6,7,8,12,16,24,32,48,64,96,128,256,512,1024,2048,4096,8192,16384] do
    let near := ((List.range' 1 (w-1)).map extra).eraseDups.length
    let mut peak := 0
    for n in [4,8,16,32,64,128] do
      let r := Request.full (List.replicate n 0) [0,0,0] 64 w 32768
      let retained := perLength r n 3
      let keys := retained.map (JointFixed.key w)
      unless retained.length ≤ retainedLimit w && keys.eraseDups.length == keys.length do
        throw <| IO.userError "bound"
      peak := max peak retained.length
    IO.println s!"{w},{retainedLimit w},{near},{farKey w},{peak}"
