import RCompress.Formats.Container.TileUnpack

open RCompress RCompress.Container Tiles

def probes (n : Nat) : List Nat :=
  let high := 2^64 - 1
  let total := count n
  let cuts := [0,1,high,count (n-1),count (n-1)+count (n-4),total]
  let special := cuts.flatMap fun i => [i-1,i,i+1]
  let sample := if n ≤ 21 then List.range total else
    (List.range 31).map fun j => (min high (total-1))*j/30
  ((special.filter (· ≤ high)) ++ sample).eraseDups

def main : IO Unit := do
  IO.println "extent,compared,valid,refused_index,refused_size"
  for n in List.range 112 do
    let mut good := 0
    let mut outside := 0
    let mut large := 0
    let values := probes n
    for i in values do
      let lane := BitVec.ofNat 64 i
      let result := Register.unpack n lane
      let want := if n ≤ 103 && i < count n then some (decode n i).reverse else none
      unless result == want do throw <| IO.userError "independent decoder"
      match result with
      | none =>
        if n > 103 then large := large+1 else outside := outside+1
      | some word =>
        let some z := Register.save word | throw <| IO.userError "rejected"
        unless z.value == lane && z.extent == n do throw <| IO.userError "recode"
        good := good+1
    IO.println s!"{n},{values.length},{good},{outside},{large}"
