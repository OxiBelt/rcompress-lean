import RCompress.Formats.Zstd.Joint.PendingMerge

open RCompress Zstd Zstd.Joined Pending Hybrid Bands Merge

def main : IO Unit := do
  IO.println "left_run,right_run,horizon,raw,merged,visited_raw,visited_merged"
  for a in [0,1,15,16,34,65,65535,131073] do
    for b in [0,1,14,131071] do
      let x : Ledger := ⟨.pending 0 1 a false,[],0⟩
      let y : Ledger := ⟨.pending 0 0 b true,[],23⟩
      for i in [0,7,73,131072] do
        let all := points i x.state y.state
        let ordered := scan i x.state y.state
        unless ordered == all.mergeSort.eraseDups && ordered.length ≤ min (i+1) 73 &&
            ordered.all (compareAt x y) == all.all (compareAt x y) do
          throw <| IO.userError "ordered"
        IO.println s!"{a},{b},{i},{all.length},{ordered.length},{visits x y all},{visits x y ordered}"
