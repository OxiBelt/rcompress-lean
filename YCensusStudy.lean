import RCompress.Formats.Zstd.Reverse.AnchorCensus

open RCompress LZ Zstd Backward Anchor

def main : IO Unit := do
  IO.println "n,w,inputs,parses,paths,selected,prices,bytes,issues"
  for n in [:9] do
    for w in [3,8] do
      let mut total := 0
      let mut valid := 0
      let mut seen := 0
      let mut prices := 0
      let mut bytes := 0
      let mut issues := 0
      for i in [:2^n] do
        let v := (List.range n).map fun j => UInt8.ofNat (i/2^j%2)
        let r := Joined.Request.full v 11 w
        let opts := Screen.winners r
        let x := opts.map (Screen.price r)
        let y := (Search.baseline.solve (Search.Wire.fresh r)).map Search.view
        unless x.length == y.length && !x.isEmpty && x.all y.contains &&
            y.all x.contains do throw <| IO.userError "screening"
        total := total+(LZ.enumerate Group.limits [] v).length
        valid := valid+(Post.paths r).length
        seen := seen+(Screen.candidates r).length
        prices := prices+opts.length
        bytes := bytes+(x.map Prod.fst).sum
        issues := issues+(x.map Prod.snd).sum
      IO.println s!"{n},{w},{2^n},{total},{valid},{seen},{prices},{bytes},{issues}"
