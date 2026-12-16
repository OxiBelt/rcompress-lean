import RCompress.Formats.Zstd.Reverse.AnchorPayload

open RCompress LZ Zstd Backward Backward.Anchor

def main : IO Unit := do
  IO.println "n,parses,normal,bit_failure,still_byte_exact,byte_failure,raw_equal"
  for n in [:11] do
    let mut total := 0
    let mut neat := 0
    let mut paid := 0
    let mut unchanged := 0
    for i in [:2^n] do
      let v := (List.range n).map fun j => UInt8.ofNat (i/2^j%2)
      for ts in LZ.enumerate Group.limits [] v do
        let lo := Anchor.quote initial ts
        let hi := Joined.Stored.measured ts
        let prices := (assignments initial (asks 0 ts)).map fun z => Floor.measure ts z.1
        unless !prices.isEmpty && prices.all (fun p => lo ≤ p && p ≤ hi) do
          throw <| IO.userError "interval"
        total := total+1
        if normal ts then
          unless prices.contains lo &&
              (Search.serialize ts (values initial ts)).length == lo do
            throw <| IO.userError "attainment"
          neat := neat+1
        else if !prices.contains lo then
          paid := paid+1
        if lo == hi then unchanged := unchanged+1
    IO.println s!"{n},{total},{neat},{total-neat},{total-neat-paid},{paid},{unchanged}"
