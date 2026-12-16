import RCompress.Formats.Zstd.Joint.PendingBound

open RCompress Zstd Zstd.Joined Pending Guard

namespace ZGateStudy

def fixture : List Late := [.raw,.pending 0 0 0 true,.pending 3 1 15 true,
  .pending 3 1 16 false,.pending 2 0 24 false,.pending 0 2 63 false,
  .pending 0 1 65536 false,.pending 0 1 65536 true,.pending 0 0 131071 true]

end ZGateStudy

def main : IO Unit := do
  IO.println "difference,pairs,status,same,accepted_by_bound,rejected_by_bound,residual,total_true"
  let data := ZGateStudy.fixture
  for d in [0,1,8,15,16,17,18,20,22,23,24,25,32] do
    let mut status := 0
    let mut same := 0
    let mut low := 0
    let mut high := 0
    let mut left := 0
    let mut passes := 0
    for a in data do
      for b in data do
        for (s,t) in [(0,d),(d,0)] do
          let x : Ledger := ⟨a,[],s⟩
          let y : Ledger := ⟨b,[],t⟩
          let k := early x y
          if a.done != b.done then status := status+1
          else if a == b then same := same+1
          else if k == some true then low := low+1
          else if k == some false then high := high+1
          else left := left+1
          for i in [0,17,131072] do
            let v := Bands.check i x y
            unless k.getD v == v do throw <| IO.userError "wrong early result"
            if v then passes := passes+1
    let count := 2*data.length*data.length
    IO.println s!"{d},{count},{status},{same},{low},{high},{left},{passes}"
