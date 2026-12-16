import RCompress.Formats.Zstd.Reverse.AfterSelection

open RCompress LZ Wave Zstd Backward

def main : IO Unit := do
  IO.println "n,w,inputs,parses,selected,prices,tie_surplus"
  for n in [:9] do
    for w in [2,4,8] do
      let mut paths := 0
      let mut kept := 0
      let mut prices := 0
      for i in [:2^n] do
        let v := (List.range n).map fun j => UInt8.ofNat (i/2^j%2)
        let r := Joined.Request.full v 7 w
        let all := Post.paths r
        let front := Post.keep r
        let table := all.map fun ts =>
          ((Joined.Stored.body ts).length,(Direct.plan w (Shortcut.program r.work.cap ts)).length)
        let best := Joint.Oracle.pareto table
        let set := (all.zip table).filterMap fun (ts,price) =>
          if best.contains price then some ts else none
        unless front == set && !front.isEmpty do throw <| IO.userError "preserve ties"
        paths := paths + all.length
        kept := kept + front.length
        prices := prices + best.length
      IO.println s!"{n},{w},{2^n},{paths},{kept},{prices},{kept-prices}"
