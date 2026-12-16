import RCompress.Formats.Brotli.Reference.JointOptimum

open RCompress Brotli Brotli.Encode Brotli.Singleton

def main : IO Unit := do
  IO.println "distance,large,window,postfix,direct,tag,extra,price,oldPrice"
  let tests := [1,2,4,7,8,9,15,16,17,32,48,49,112,113,65520,16777200,67108860,67108861,
    536870992,536870993,536871000,536871001,2^31,2^32,2^40,2^62-16,2^62+534773744,wideMax]
  for d in tests do
    let best := Singleton.choose d
    let p := params best.window.large best.config
    let i := best.index
    unless p.resolve {} i.code i.extra == d && decide (p.allowed i.code) &&
        best.price ≤ 82 && best.window.large == decide (d > ordinaryMax) do
      throw <| IO.userError "domain"
    let old := params false Singleton.start
    let prev := numeric old d
    let prior := if old.allowed prev.code then toString (1+fee false Singleton.start prev) else "-"
    IO.println s!"{d},{best.window.large},{best.window.bits},{best.config.1.val},{p.direct},{i.code},{p.bits i.code},{best.price},{prior}"
