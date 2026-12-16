import RCompress.Formats.Zstd.Reverse.MergeGroups

open RCompress LZ Zstd Zstd.Quotient Backward

def source (d k n : Nat) : List Token :=
  List.replicate d (Token.lit 0) ++ [.copy d 9,.lit 1] ++
    List.replicate k (.copy d n) ++ [.lit 0,.copy 2 11,.copy 2 3]

def main : IO Unit := do
  IO.println "history,tasks,dropped,bits_saved,reserve,minimum_margin,min_bytes"
  for (r,id) in [initial,⟨1,1,1⟩,⟨64,8,4⟩].zipIdx do
    let mut tasks := 0
    let mut removed := 0
    let mut cost := 0
    let mut held := 0
    let mut margin := 1000
    let mut least := 1000
    for d in [1,2,4,7,8,15,16,61,64] do
      for k in [1,2,3,4,8,15] do
        for n in [3,4,5,33,34,35,131] do
          let ts := source d k n
          let us := Fuse.fold ts
          let a := Anchor.groups r 0 us
          let b := Anchor.groups r 0 ts
          let delta := (tally b).bits-(tally a).bits
          let reserve := gap (tally a).state (tally b).state
          let actual := Anchor.quote r ts - Anchor.quote r us
          unless b.length == a.length+k && Fuse.credit a b ≤ (tally b).bits &&
              k+k/8 ≤ actual do throw <| IO.userError "groups"
          tasks := tasks+1
          removed := removed+k
          cost := cost+delta
          held := held+reserve
          margin := min margin (delta-reserve-9*k)
          least := min least actual
    IO.println s!"{id},{tasks},{removed},{cost},{held},{margin},{least}"
