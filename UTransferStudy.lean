import RCompress.Formats.Zstd.Reverse.MergeTransfer

open RCompress Zstd Zstd.Quotient Backward.Fuse

def main : IO Unit := do
  IO.println "terminal,ll,ml,trials,min_net,ties,max_net"
  for last in [true,false] do
    for l in [:if last then 1 else 4] do
      for m in [:if last then 1 else 3] do
        let state : Zstd.Quotient.Class := ⟨l,m⟩
        let mut low := 100
        let mut high := 0
        let mut ties := 0
        let mut trials := 0
        for k in [0,1,2,4,16,25,32,254] do
          for v in [1,2,3,4,63,64,100,512] do
            for n in [3,4,33,34,35,66,130,131,258] do
              for q in [3,4,33,34,35,66,130,131,258] do
                let delta := net state last k v n q
                unless delta ≥ 9 do throw <| IO.userError "transition"
                if delta < low then
                  low := delta
                  ties := 1
                else if delta == low then ties := ties+1
                high := max high delta
                trials := trials+1
        IO.println s!"{last},{l},{m},{trials},{low},{ties},{high}"
