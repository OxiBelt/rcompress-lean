import RCompress.Formats.Zstd.Reverse.ChoiceLedger

open RCompress LZ Zstd Backward

def main : IO Unit := do
  IO.println "length,assignments,min_payload,max_payload,lower,escaped"
  for n in [:10] do
    let mut checked := 0
    let mut lo := 999
    let mut hi := 0
    let mut short := 0
    let mut winning := 0
    for k in [:2^n] do
      let v := (List.range n).map (fun j => UInt8.ofNat (k/2^j%2))
      let u := Wave.Alphabet.single v
      let baseline := (selectBlock true v).payload.length
      for ts in LZ.enumerate Group.limits [] v do
        let raw := (Joined.Stored.body ts).length
        for (vs,_) in Zstd.assignments Zstd.initial (asks 0 ts) do
          let xs := Backward.fill ts vs
          let payload := Backward.body xs
          let b : Block := ⟨true,2,payload.length,payload⟩
          unless payload.length == Backward.price u xs / 8 &&
              Zstd.decode Zstd.http n (plainHeader.bytes ++ b.bytes) == some v do
            throw <| IO.userError "wire"
          checked := checked+1
          lo := min lo payload.length
          hi := max hi payload.length
          if payload.length < raw then short := short+1
          if payload.length < baseline then winning := winning+1
    IO.println s!"{n},{checked},{lo},{hi},{short},{winning}"
