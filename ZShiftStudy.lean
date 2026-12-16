import RCompress.Formats.Zstd.Joint.PriceShift

open RCompress LZ Zstd Zstd.Joined Stored Compact Box

def main : IO Unit := do
  IO.println "single,position,fixtures,contexts,lit_checks,match_checks"
  for u in [false,true] do
    for i in [0,1,3,31,32,64,4096] do
      let mut fixtures := 0
      let mut contexts := 0
      let mut lits := 0
      let mut copies := 0
      for a in [0,1,31,32,4095,4096] do
        for b in [0,1,127,128,32511,32512] do
          for t in [Token.lit 0,.copy 1 3,.copy 4 15] do
            let old := classify u (i+t.size) a b
            let (key,k) := deposit u i t old
            fixtures := fixtures+1
            for l in [0,i/2,i] do
              for c in [0,i/6,i/3] do
                unless k+due u key l c == due u old (dl t+l) (ds t+c) do
                  throw <| IO.userError "shift"
                contexts := contexts+1
                match t with
                | .lit _ => lits := lits+1
                | .copy .. => copies := copies+1
      IO.println s!"{u},{i},{fixtures},{contexts},{lits},{copies}"
