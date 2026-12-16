import RCompress.Formats.Brotli.Scalars.PayloadRebuild

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "leader,bytes,patterns,tests,modulus"
  for x in ([0,127,128,191,192,223,224,239,240,247,248,255] : List UInt8) do
    let mut trials := 0
    let mut seen := []
    let mut m := 0
    for k in [:64] do
      let ys := [UInt8.ofNat (64*(k%4)),UInt8.ofNat (64*(k/4%4)),UInt8.ofNat (64*(k/16))]
      let part := (x::ys).take (need x)
      let v := image part
      m := v.shape.modulus
      seen := v.shape :: seen
      for n in [0,1,63,64,127,128,2047,2048,65535,65536,2097151,2097152,16777215] do
        let out := assemble v.shape n
        let w := image out
        unless w.shape == v.shape && w.value == n%m && out.length == part.length do
          throw <| IO.userError "tag"
        trials := trials+1
    IO.println s!"{x.toNat},{need x},{seen.eraseDups.length},{trials},{m}"
