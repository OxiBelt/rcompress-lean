import RCompress.Formats.Zstd.Templates.PriceTies

open RCompress Zstd Templates Huffman
def main : IO Unit := do
  IO.println "chunk,plain,local,install_on_first,local_first_raw,penalty"
  for n in [24:44] do
    let xs := List.replicate (n-1) (240 : UInt8) ++ [255]
    let raw := wrap [selectBlock false xs,selectBlock true xs]
    let localWire := Templates.build plain Group.identity n (xs++xs)
    let earlier := install 240 xs xs
    let rows := Group.blocks (Group.withTrees (fast plain) Group.identity) n (xs++xs)
    let firstRaw := (rows.head?.map (·.kind)) == some 0
    unless readSeriesFast http (n*2) earlier == some (xs++xs) &&
        readSeriesFast http (n*2) localWire == some (xs++xs) do throw <| IO.userError "frame"
    if n == 38 then
      unless localWire == Tie.localFrame && earlier == Tie.globalFrame &&
          localWire.length == 88 && earlier.length == 74 do throw <| IO.userError "tie"
    IO.println s!"{n},{raw.length},{localWire.length},{earlier.length},{firstRaw},{localWire.length-earlier.length}"
