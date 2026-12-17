import RCompress.Formats.Zlib.Preset.PresetSeparation

namespace Experiments.NAWrapStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

def run : IO Unit := do
  IO.println "index,otherID,rawBudget,outputBudget,needed,equivalent,attempts,separated"
  let h := Zlib.Header.make 0 true
  for i in [0,1,15,16,17,4095,4096] do
    let suffix : Bytes := List.replicate i 99
    let d := [1,2,1] ++ suffix
    for mismatch in [false,true] do
      let e := (if mismatch then [3,4,5] else [2,0,2]) ++ suffix
      let words := [Preset.envelope d Preset.vacant [],
        Preset.envelope d (Preset.probe i) (periodic d (i+1) 3),
        Preset.envelope e (Preset.probe i) (periodic e (i+1) 3)]
      for b in [:7] do
        for k in [0,2,3,4] do
          let r := Preset.need h.window b k
          let allowed := words.filter fun s => s.length ≤ b+8
          let same := b < 2 || (Adler.digest d == Adler.digest e && retain r d == retain r e)
          let observed := allowed.any fun s => Zlib.decode (some d) k (h.bytes++s) !=
            Zlib.decode (some e) k (h.bytes++s)
          unless same != observed do throw <| IO.userError "witness set"
          IO.println s!"{i},{mismatch},{b},{k},{r},{same},{allowed.length},{observed}"

end Experiments.NAWrapStudy
