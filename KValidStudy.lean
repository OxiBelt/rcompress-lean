import RCompress.Formats.Container.WitnessArchive

open RCompress RCompress.Container RCompress.Container.Stream Pressure.Fill

namespace KValidStudy

def run (p : Policy) (s : Brotli.Standard) (n : Nat) : IO Unit := do
  let xs := wire p.profile.convention n
  let cut := pos n
  let endAt := cut+9+n
  let parts := [[],xs.take cut,(xs.drop cut).take 8,[],(xs.drop (cut+8)).take (n+1),xs.drop endAt]
  let some ref := extract p s 0 xs | throw <| IO.userError "batch"
  let mut checks := 0
  unless ref.visible == List.replicate (later n+1) ([] : Bytes) do
    throw <| IO.userError "resources"
  for guarded in [false,true] do
    for cap in [n-1,n,n+1] do
      let expected := if cap < n then none else some (ref,0)
      unless Packed.decode guarded p s 0 cap parts == expected &&
          Extraction.decode p s 0 cap parts == expected do
        throw <| IO.userError "threshold"
      checks := checks+1
  let mut rejected := 0
  for a in [cut+8,cut+9,endAt-1,endAt] do
    let edit := xs.modify a (· ^^^ 1)
    let answer := Packed.decode false p s 0 full [edit]
    unless answer.map Prod.fst == extract p s 0 edit do throw <| IO.userError "edit"
    if answer.isNone then rejected := rejected+1
  IO.println s!"{p.profile.convention == .ordering},{p.profile.paddingAfterFooter},{n},{ref.visible.length},{checks},{rejected}"

end KValidStudy

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "tables"
  IO.println "ordering,pad,cap,resources,admission_checks,edited_rejections"
  for c in [Convention.main,.ordering] do
    for tail in [true,false] do
      for n in [8,9,10,11,16,20,24,28,31,32,33,54,55,126,127,128,129,670,671,2048,4097] do
        KValidStudy.run {profile := ⟨c,tail⟩} s n
