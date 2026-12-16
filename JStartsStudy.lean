import RCompress.Formats.Deflate.Learned.LearnedStarts

open RCompress Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "width,prior,now,band,near,far"
  let mut prior := 0
  let mut observed := 0
  for w in [1:16386] do
    let ds := Skyline.starting w
    let n := Skyline.slots w
    unless ds.length == Skyline.nearSlots w && ds.length+1 == n && prior ≤ n && n ≤ 27 do
      throw <| IO.userError "step"
    if n > prior then
      observed := observed+1
      IO.println s!"{w},{prior},{n},{symbol (w-1)},{ds.length},1"
    prior := n
  unless observed == 27 do throw <| IO.userError "all"
