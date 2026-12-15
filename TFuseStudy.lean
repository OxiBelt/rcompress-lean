import RCompress.Formats.Container.TileFusion

open RCompress RCompress.Container Tiles

def check (c : Convention) (xs : Bytes) : IO Bool := do
  let x := Fusion.encode c xs
  let ref := Codec.encode c xs
  unless x == (if xs.length ≤ 112 then ref else none) do throw <| IO.userError "save"
  if let some r := x then
    unless Fusion.decode c r == some xs && r.id < 2^64 do throw <| IO.userError "load"
  return x.isSome

def main : IO Unit := do
  IO.println "ordering_bit,extent,canonical,accepted,mutations,accepted_mutations,indices,valid"
  for c in [Convention.main,.ordering] do
    for n in List.range 14 ++ [24,32,48,64,80,96,100,101,102,103,104,105,127] do
      let k := count n
      let cases := min 33 k
      let mut hits := 0
      let mut tested := 0
      let mut edits := 0
      for j in [0:cases] do
        let id := (k-1)*j/(cases-1)
        let xs := initial c (decode n id).reverse
        if ← check c xs then hits := hits+1
        for i in [:xs.length] do
          tested := tested+1
          if ← check c (xs.modify i (· ^^^ 1)) then edits := edits+1
      let probes := [0,k-1,k,k+1,2^64-1,2^64,2^64+1]
      let mut valid := 0
      for id in probes do
        let r := Codec.Key.mk n id
        let got := Fusion.decode c r
        unless got == (if n ≤ 103 then Codec.decode c r else none) do
          throw <| IO.userError "index"
        if got.isSome then valid := valid+1
      IO.println s!"{c == .ordering},{n},{cases},{hits},{tested},{edits},{probes.length},{valid}"
