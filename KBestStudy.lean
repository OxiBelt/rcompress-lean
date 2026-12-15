import RCompress.Formats.Container.SavingsEnvelope

open RCompress RCompress.Container RCompress.Container.Stream Pressure

namespace KBestStudy

def run (s : Brotli.Standard) (cap : Nat) (materialize : Bool) : IO Unit := do
  let some g := maximum cap | do
    unless cap < 3 do throw <| IO.userError "feasibility"
    IO.println s!"{cap},{effectiveCap cap},false,0,0,0,0"
    return
  let n := effectiveCap cap
  unless g.total == (if n ≤ 7 then n+6 else n+8) && g.field == 9 do
    throw <| IO.userError "price"
  let mut checked := 0
  if materialize then
    for conv in [Convention.main,.ordering] do
      for tail in [false,true] do
        let p : Policy := {profile := ⟨conv,tail⟩}
        let data := exampleBytes p.profile cap
        let result := Extraction.decode p s 0 cap [data]
        unless result.isSome && measured p s 0 cap data == g &&
            Packed.decode true p s 0 cap [data.take 7,[],data.drop 7] == result &&
            (Extraction.decode p s 0 (cap-1) [data]).isNone do
          throw <| IO.userError "witness"
        checked := checked+1
  IO.println s!"{cap},{n},true,{g.field},{g.body},{g.total},{checked}"

end KBestStudy

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "tables"
  IO.println "cap,effective,possible,field,body,combined,checked_wires"
  for n in [:81] do KBestStudy.run s n true
  for n in [127,128,256,512,670,671,1024] do KBestStudy.run s n true
  for n in [2^32,2^56,2^63-2,2^63-1,2^63,2^64-1,2^128] do KBestStudy.run s n false
