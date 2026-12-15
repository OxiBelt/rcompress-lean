import RCompress.Formats.Gzip.ExtraIndex

open RCompress Gzip Gzip.Subfields

namespace GMarksStudy

def candidates (n : Nat) : List (List Subfield) :=
  if n == 0 then [[]] else
    (List.range (n-3)).attach.flatMap fun ⟨k,h⟩ =>
      (candidates (n-4-k)).map (⟨17,23,List.replicate k 2⟩::·)
termination_by n
decreasing_by have := List.mem_range.mp h;omega

def trial (limit : Nat) : IO Unit := do
  let cases := candidates limit
  let mut masks := 0
  let mut size := 0
  let mut changes := 0
  let mut certified := 0
  let mut validation := 0
  for xs in cases do
    let data := bytes xs
    let obs := directory data
    unless obs == some (xs.map project) && data.length == limit do throw <| IO.userError "shape"
    let mut essential := []
    let mut guarded := 0
    for j in [:limit] do
      -- Include a change even if the original octet is already 0 or 1.
      let mut differs := false
      let mut invalid := false
      for b in [0,1,2,3,4,255] do
        let value := directory (data.set j b)
        differs := differs || value != obs
        invalid := invalid || value.isNone
        changes := changes+1
      if differs then essential := j::essential
      if invalid then guarded := guarded+1
    validation := validation+guarded
    unless essential.reverse == marks xs do throw <| IO.userError "support"
    let mut best := limit+1
    let mut count := 0
    for bitset in [:2^limit] do
      masks := masks+1
      if essential.all bitset.testBit then
        best := min best ((List.range limit).filter bitset.testBit).length
        count := count+1
    unless best == 4*xs.length && count == 2^(mass xs) do throw <| IO.userError "minimum"
    size := size+best
    certified := certified+count
  IO.println s!"{limit},{cases.length},{changes},{masks},{certified},{size},{validation}"

end GMarksStudy

def main : IO Unit := do
  IO.println "bytes,layouts,mutations,masks,certificates,required,validation_witnesses"
  for n in [:16] do GMarksStudy.trial n
