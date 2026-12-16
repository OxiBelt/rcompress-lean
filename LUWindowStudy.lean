import RCompress.Formats.Brotli.Reference.WindowPrice

open RCompress Brotli Brotli.Encode Brotli.Singleton

def main : IO Unit := do
  IO.println "large,wbits,window,headerBits,roundtrip"
  for large in [false,true] do
    for n in [10:63] do
      if !large && n > 24 then continue
      let w : Window := ⟨n,large⟩
      let some (v,r) := (window true).run (w.wire++[true,false])
        | throw <| IO.userError "window"
      unless w == v && r == [true,false] && (if large then w.wire.length == 14
          else decide (w.wire.length ≥ 1)) do throw <| IO.userError "price"
      IO.println s!"{large},{n},{w.size},{w.wire.length},true"
