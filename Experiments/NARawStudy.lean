import RCompress.Formats.Zlib.Preset.ShortStreams

namespace Experiments.NARawStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

def run : IO Unit := do
  IO.println "input,credit,slots,cases,accepted,failed,withTail"
  let h := (List.range 32).map fun i => UInt8.ofNat (i*37+9)
  for len in [:7] do
    let population := if len ≤ 2 then 256^len else 512
    let random := (List.range population).map fun i =>
      Wire.little len (if len ≤ 2 then i else (i+3)*4174139017+71*i*i+311)
    let cases := random ++ ([0,1,15,16,31,32,4095,4096,32767].map fun i =>
      ((Preset.probe i)++[7,8,9,10]).take len)
    for k in [0,1,2,3,5] do
      let visible := Preset.need 32768 len k
      let g := retain visible h
      let mut accept := 0
      let mut tails := 0
      for x in cases do
        let a := Deflate.readStream .complete 32768 h k x
        let b := Deflate.readStream .complete 32768 g k x
        unless a == b do throw <| IO.userError "budgeted history"
        if let some (_,rest) := a then
          accept := accept+1
          if !rest.isEmpty then tails := tails+1
      IO.println s!"{len},{k},{visible},{cases.length},{accept},{cases.length-accept},{tails}"

end Experiments.NARawStudy
