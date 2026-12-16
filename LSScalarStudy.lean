import RCompress.Formats.Brotli.Scalars.UnitAgreement

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "lead,needed,tests,complete,short,mutations"
  for i in [:256] do
    let x := UInt8.ofNat i
    let w := need x
    let mut tested := 0
    let mut full := 0
    let mut changed := 0
    for k in [:64] do
      let ys := [UInt8.ofNat (64*(k%4)+63),UInt8.ofNat (64*(k/4%4)+1),UInt8.ofNat (64*(k/16)+62)]
      for n in [1:w+1] do
        for p in ([0,1,63,127,128,32767,32768,32769,65535] : List Parameter) do
          let part := (x::ys).take n
          let actual := move (displacement p) part
          let expected := applyUnits (.shift p.val) false part
          unless actual == expected && (n == w || actual == part) do
            throw <| IO.userError "arithmetic"
          tested := tested+1
          if n == w then full := full+1
          if part != actual then changed := changed+1
    IO.println s!"{i},{w},{tested},{full},{tested-full},{changed}"
