import RCompress.Formats.Zlib.Preset.FiniteBasis

namespace Experiments.NBTestStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

def run : IO Unit := do
  IO.println "index,cinfo,window,raw,credit,demand,yesCount,answers"
  for q in List.finRange 11 do
    let z := Signature.query q
    let grants := (List.range 11).map fun t => matchesQuery t z.head z.raw z.credit
    let code := String.ofList (grants.map fun b => if b then '1' else '0')
    unless z.demand == q.val && grants.count true == 11-q.val &&
        Zlib.Header.read z.head.bytes == some (z.head,[]) && z.head.preset do
      throw <| IO.userError "distinguishing query"
    IO.println s!"{q.val},{z.head.info},{z.head.window},{z.raw},{z.credit},{z.demand},{grants.count true},{code}"

end Experiments.NBTestStudy
