import RCompress.Formats.Zstd.Joint.PricePrepend

open RCompress LZ Zstd Zstd.Joined Stored Compact Box

def main : IO Unit := do
  IO.println "u,tail,copy_length,contexts,minimum,maximum"
  let tails : List (List Token) := [[],[.lit 1],[.copy 1 3],
    [.lit 0,.copy 3 5,.copy 1 4]]
  for u in [false,true] do
    for (ts,id) in tails.zipIdx do
      for n in [3,33,35,128,1024] do
        let old : Box.Ledger := ⟨atRow u (128+n) ts,[],112⟩
        let mut checked := 0
        let mut lo := 1000000
        let mut hi := 0
        for d in [1,4,28,128] do
          let new := Box.extend u (.copy d n) old
          for l in [0,31,128] do
            for c in [0,1,42] do
              for p in [0,1,15,24,31,32,127,128] do
                let expected := includeCopy ⟨p,d+3,n⟩ old.state.late.done
                  (Box.eval u old l (c+1) 0)
                let actual := Box.eval u new l c p
                unless actual == expected do throw <| IO.userError "copy"
                checked := checked+1
                lo := min lo actual.bits
                hi := max hi actual.bits
        IO.println s!"{u},{id},{n},{checked},{lo},{hi}"
