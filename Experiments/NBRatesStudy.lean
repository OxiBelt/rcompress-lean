import RCompress.Formats.Zlib.Preset.DecisionStorage

namespace Experiments.NBRatesStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

def run : IO Unit := do
  IO.println "records,nibbles,radix32,radix64,tail,prefer,frontier"
  for n in (List.range 100)++[127,128,129,255,256,257,512,1024,4095,4096,32768] do
    let a := pairedBytes n
    let b := denseBytes n
    let c := 8*((n+17)/18)
    let tail := 4*(n/9)+pairedBytes (n%9)
    unless (n < 47 || b ≤ a) && (n < 65 || b < a) && tail ≤ b && tail ≤ a && b ≤ c do
      throw <| IO.userError "rounded charge"
    if n == 46 && b ≤ a then throw <| IO.userError "last loss"
    if n == 64 && a != b then throw <| IO.userError "last tie"
    let name := if b < a then "nine" else "pair"
    let front := if b < a then "pair+nine" else "pair"
    IO.println s!"{n},{a},{b},{c},{tail},{name},{front}"

end Experiments.NBRatesStudy
