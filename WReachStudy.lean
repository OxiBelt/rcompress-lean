import RCompress.Algorithms.Waves.BoundaryScan

open RCompress RCompress.LZ.Wave RCompress.LZ.Wave.Local

namespace WReachStudy

def test (w mask : Nat) : IO Unit := do
  let xs := (List.range 61).map fun i =>
    if mask == 0 then Op.back 1 else
      if i%11 == 2 then .byte 0 else .back (1+(mask*i*37+i*i)%13)
  let d := Local.depth w
  let menu := (List.range (d+4)).map fun j => Mode.mk (if j%2 == 0 then w else w/2) j
  let mut previous := menu.map (fun m => (m,0))
  let mut checks := 0
  let mut maximum := 0
  let mut fallback := 0
  for i in [:xs.length] do
    let steps := Bank.values xs w (i+1) 0 d
    let now := widen w steps.toArray previous
    for (m,len) in now do
      unless i+1-len == earliest xs m (i+1) && len ≤ min m.width (i+1) do
        throw <| IO.userError "endpoint"
      if m.stages > d then
        unless len == min m.width (i+1) do throw <| IO.userError "omitted column"
        fallback := fallback+1
      checks := checks+1
      maximum := max maximum len
    previous := now
  IO.println s!"{w},{mask},{d},{menu.length},{checks},{fallback},{maximum}"

end WReachStudy

def main : IO Unit := do
  IO.println "width,pattern,computed_depth,modes,updates,width_only,longest"
  for w in [0,1,2,3,4,5,7,8,9,16,17,32] do
    for mask in [:4] do WReachStudy.test w mask
