import RCompress.Formats.Zstd.Templates.Schedule.Robust.CommitmentPrice

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "origin,fee,tests,paidMore,largest,firstLength"
  for a in List.finRange 241 do
    let mut count := 0
    let mut hi := 0
    let mut index := 0
    for n in [2:45] do
      let x := List.replicate (n-1) (UInt8.ofNat a.val) ++ [UInt8.ofNat (a.val+15)]
      let js := [job x]
      let l := run none js
      let ans := compareExits none js l
      unless estimate l js == value none js && ans.added ≤ 6 && ans.limit ≤ 7 do
        throw <| IO.userError "premium"
      if ans.added > 0 then count := count+1
      if ans.added > hi then
        hi := ans.added
        index := n
    IO.println s!"{a.val},{credit (some a)},43,{count},{hi},{index}"
