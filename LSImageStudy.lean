import RCompress.Formats.Brotli.Scalars.ScalarFields

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "lead,available,modulus,minimum,maximum,patterns"
  for i in [:256] do
    let x := UInt8.ofNat i
    for n in [1:5] do
      let mut values := []
      let mut shapes := []
      for k in [:64] do
        let part := (x::[UInt8.ofNat (64*(k%4)+k),UInt8.ofNat (64*(k/4%4)+63-k),
          UInt8.ofNat (64*(k/16)+(k*27)%64)]).take n
        let v := image part
        unless v.value < modulus part && ((modulus part == 1) == (need x != n || lead x == .skip)) do
          throw <| IO.userError "payload"
        values := v.value::values
        shapes := v.shape::shapes
      let m := modulus ((x::[0,0,0]).take n)
      IO.println s!"{i},{n},{m},{values.min?.getD 0},{values.max?.getD 0},{shapes.eraseDups.length}"
