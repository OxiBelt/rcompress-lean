import RCompress.Formats.Deflate.Learned.SkylineMaximum

open RCompress LZ Deflate Deflate.Learned
def main : IO Unit := do
  IO.println "width,slots,calendar,network,terms"
  for w in [1,2,4,8,32,128,6145,8193,8194,16385] do
    let r := Skyline.request w
    let choices := Skyline.Schedule.edges Extreme.model r
    let xs := choices .scalar r.history.length
    let ys := choices .tree r.history.length
    let asCopy := xs.filterMap Skyline.rootKeys
    let all := ys.filterMap (Skyline.Schedule.get 3)
    unless xs == ys && asCopy.length == Skyline.slots w && asCopy == all do
      throw <| IO.userError "maximum"
    IO.println s!"{w},{Skyline.slots w},{asCopy.length},{all.length},{xs.length}"
