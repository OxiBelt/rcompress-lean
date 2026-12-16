import RCompress.Formats.Zstd.Reverse.ChoiceOffers

open RCompress LZ Wave Zstd Backward Backward.Search

def main : IO Unit := do
  IO.println "distance,tuples,raw,live,at_initial,positive_history"
  let keys : List Packed := none :: (Backward.Alphabet.menu [1,2,3,4]).map some
  for d in [0,1,2,3,4,5,8,131071] do
    let t := if d = 0 then Token.lit 65 else Token.copy d 3
    let mut trial := 0
    let mut live := 0
    let mut atZero := 0
    let mut atOne := 0
    for demand in keys do
      let s : Search.State := ⟨Joined.Stored.Compact.atRow false 8 [],demand⟩
      let menu := Search.offers false s t
      let keep := menu.map (·.tag)
      let tags := Search.codes t
      trial := trial+tags.length
      live := live+menu.length
      unless menu.length ≤ 4 do throw <| IO.userError "count"
      for v in tags do
        let full := (expand demand).prepend t v
        unless keep.contains v == full.live do throw <| IO.userError "availability"
        if full.Holds 0 Zstd.initial then atZero := atZero+1
        if full.Holds 1 Zstd.initial then atOne := atOne+1
    IO.println s!"{d},{keys.length},{trial},{live},{atZero},{atOne}"
