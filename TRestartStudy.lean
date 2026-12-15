import RCompress.Formats.Container.TileRestart

open RCompress RCompress.Container Tiles Tiles.Blocks.Restart

namespace TRestartStudy

def plan (c d : Nat) : Plan :=
  (List.range d).map fun k => exampleOf c (k+1) ((k+1)/2)

def test (c d : Nat) : IO Unit := do
  let gs := plan c d
  let bs := wire c d gs
  let post : Wire.Bits := [false,true,false,true,true]
  let n := gs.length
  let part := tags d gs
  let raw := body c gs
  let some (ts,rest) := readTags d n (bs++post) | throw <| IO.userError "tag"
  unless ts == gs.map describe && rest == raw++post && skip c ts == raw.length &&
      parse c d n (bs++post) == some (gs,post) &&
      bs.length == (gs.map (cost c d)).sum do throw <| IO.userError "wire"
  let mut random := 0
  for (tag,i) in ts.zipIdx.reverse do
    unless slice c (ts.take i) tag rest == gs[i]? do throw <| IO.userError "address"
    random := random+1
  let checks := if bs.length ≤ 100 then List.range bs.length else
    [0,1,part.length/2,part.length-1,part.length,bs.length/2,bs.length-1].eraseDups
  let mut rejected := 0
  let mut accepted := 0
  for i in checks do
    let changed := bs.modify i (!·)
    match parse c d n changed with
    | none => rejected := rejected+1
    | some (us,tail) =>
      unless wire c d us ++ tail == changed && us != gs do throw <| IO.userError "recode"
      accepted := accepted+1
  if n > 0 then
    unless (parse c d n bs.dropLast).isNone do throw <| IO.userError "short"
  IO.println s!"{c},{d},{gs.flatten.length},{n},{part.length},{raw.length},{random},{accepted},{rejected}"

end TRestartStudy

def main : IO Unit := do
  IO.println "cap,depth,groups,runs,tag_bits,body_bits,independent_slices,changed_valid,changed_rejected"
  for c in [4,6,9,16,32,64,101,103] do
    for d in [0,1,2,3,4,6,8] do TRestartStudy.test c d
