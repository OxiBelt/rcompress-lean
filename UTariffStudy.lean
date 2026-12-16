import RCompress.Formats.Zstd.Reverse.DeferredTariff

open RCompress LZ Wave Zstd Backward Backward.Deferred

def main : IO Unit := do
  IO.println "n,parses,normal,realized,before_close,numeric_bytes"
  for n in [:10] do
    let mut total := 0
    let mut emitted := 0
    let mut normal := 0
    let mut subtotal := 0
    let mut paid := 0
    for i in [:2^n] do
      let v := (List.range n).map fun j => UInt8.ofNat (i/2^j%2)
      let q := Search.Wire.fresh (Joined.Request.full v 7 4)
      let engine := Deferred.machine q
      for ts in LZ.enumerate Group.limits [] v do
        let amount := engine.cost ts
        let bytes := amount/8
        unless amount == Deferred.reference (Wave.Alphabet.single v) initial ts &&
            bytes == Anchor.quote initial ts do throw <| IO.userError "account"
        total := total+1
        subtotal := subtotal+(engine.record ts).bits
        paid := paid+bytes
        if Anchor.normal ts then
          normal := normal+1
          unless bytes == (Fuse.emit initial ts).length do throw <| IO.userError "price"
        let all := assignments initial (asks 0 ts)
        if all.any (fun z => Floor.measure ts z.1 == bytes) then emitted := emitted+1
    IO.println s!"{n},{total},{normal},{emitted},{subtotal},{paid}"
