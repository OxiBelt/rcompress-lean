import RCompress.Experiments.DirectoryInputs
import RCompress.Cost.DirectoryRequest

open RCompress Container
namespace CDirectoryStudy
open Access

def test (p : Profile) (key : String) (bs : Bytes) : IO Unit := do
  let a := bs.toArray
  let some frame := inspect p bs | throw <| IO.userError s!"layout {key}"
  let target := listed frame.entries
  let active := p.convention.footer frame.flags
  let ptr := (frame.entries.filterMap Located.directory).head?.map Prod.fst |>.getD 0
  let count := (target.map (·.entries.length)).getD 0
  let size := if ptr == 0 then 0 else (request a ptr).getD 0
  let mut costs := #[]
  for promised in [false,true] do
    let observed := index p.convention promised a
    unless observed == some target do throw <| IO.userError "lookup"
    let fee := if active then cost promised a ptr else 1
    unless fee ≤ size+38 && size ≤ fee do throw <| IO.userError "budget"
    costs := costs.push fee
  let label := if p.convention == .main then "main" else "ordering"
  IO.println s!"{label},{key},{a.size},{ptr},{count},{size},{costs[0]!},{costs[1]!}"

def negative (p : Profile) : IO Unit := do
  let data := Examples.copiedWrong (p.convention.encode true)
  unless (inspect p data).isNone && (index p.convention false data.toArray).isSome do
    throw <| IO.userError "untrusted layout"

end CDirectoryStudy

def main : IO Unit := do
  IO.println "interpretation,case,bytes,pointer,entries,directory_bytes,checked_samples,promised_samples"
  for mode in [Convention.main,.ordering] do
    let p := Profile.mk mode false
    for (key,bs) in Access.Examples.inputs p do CDirectoryStudy.test p key bs
    CDirectoryStudy.negative p
