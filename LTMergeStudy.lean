import RCompress.Formats.Brotli.Scalars.QueryComposition

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "firstDelta,secondTests,individuallyPossible,consistent,inconsistent"
  for x in [:128] do
    let mut hits := 0
    for y in [:2048] do
      let a : Bytes := [UInt8.ofNat x]
      let b : Bytes := [UInt8.ofNat (192+y/64),UInt8.ofNat (y%64)]
      let c := Mask.compareGroups true [0,192,0] (a++b)
      unless Mask.check [0] a != .reject && Mask.check [192,0] b != .reject &&
          (c != .reject) == (x == y%128) do throw <| IO.userError "independent"
      if c != .reject then hits := hits+1
    IO.println s!"{x},2048,2048,{hits},{2048-hits}"
