import RCompress.Formats.Container.PackedGaps

open RCompress RCompress.Container Gaps

namespace LPackStudy

def test (k n : Nat) (pos : 0 < k) (p : Policy) (s : Brotli.Standard) : IO Unit := do
  let c := p.profile.convention
  let code := Choices.numbering k pos n
  let limit := min (k^n) 256
  let mut tested := 0
  for j in [0:limit] do
    let idx := j*(code.count-1)/(limit-1)
    let x := code.unrank idx
    let word := data c x.val
    unless Pack.save c k n pos word == some idx && Pack.restore c k n pos idx == some word do
      throw <| IO.userError "inverse"
    for v in [idx,0,code.count-1] do
      let tail := appendix (code.unrank v).val
      unless Pack.resume p s k n pos idx tail == (v == idx) do throw <| IO.userError "suffix"
      tested := tested+1
  unless (Pack.restore c k n pos code.count).isNone do throw <| IO.userError "index"
  IO.println s!"{c == .ordering},{k},{n},{code.count},{limit},{tested}"

def spare (c : Convention) : Bool :=
  let v : List (Fin 3) := [⟨2,by decide⟩]
  let raw := Frame.signature ++ [c.encode true,128,0,3,2,0,0]
  let p := Frame.parse raw
  p.isSome && p.map (fun f => expected f.entries) == some (Builder.dir (pieces v)) &&
    ((Pack.save c 3 1 (by decide) raw).isNone) && raw.length == (data c v).length

end LPackStudy

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "tables"
  IO.println "ordering_bit,radix,cells,capacity,words,resume_checks"
  for c in [Convention.main,.ordering] do
    unless LPackStudy.spare c do throw <| IO.userError "same rows, different padding"
    for (k,n) in [(1,1),(2,8),(3,5),(4,5),(11,4),(16,8),(128,16)] do
      if pos : 0 < k then LPackStudy.test k n pos {profile.convention := c} s
      else throw <| IO.userError "radix"
