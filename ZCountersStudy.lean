import RCompress.Formats.Zstd.Joint.ResidualLedger

open RCompress LZ Zstd Zstd.Joined Stored Compact

def main : IO Unit := do
  IO.println "single,prefix,cases,uncharged,rises,max_fee,lit_states,seq_states"
  for u in [false,true] do
    for i in [0,1,2,3,8,31,32,128,4096,65535] do
      let mut cases := 0
      let mut quiet := 0
      let mut live := 0
      let mut top := 0
      for n in [0,1,2,31,32,4095,4096,5000] do
        for k in [0,1,127,128,32511,32512,33000] do
          for t in [Token.lit 1,.copy 1 3,.copy 2 5,.copy 3 128] do
            let old := classify u (i+t.size) n k
            let (key,b) := deposit u i t old
            let prior := 8*header u n + overhead k
            let due := 8*header u (n+dl t) + overhead (k+ds t)
            unless key == classify u i (n+dl t) (k+ds t) &&
                prior+b == due do throw <| IO.userError "deposit"
            cases := cases+1
            if b == 0 then quiet := quiet+1 else live := live+1
            top := max top b
      let a := ((litKind u).classes i).length
      let b := (Kind.sequences.classes (i/3)).length
      IO.println s!"{u},{i},{cases},{quiet},{live},{top},{a},{b}"
