import RCompress.Formats.Zstd.Joint.PendingSearch

open RCompress LZ LZ.Wave Zstd Zstd.Joined Pending

namespace ZFastStudy

def trial (v : Bytes) (id k : Nat) : IO Unit := do
  let r : Joined.Request := ⟨v,17,3,k+1,16⟩
  let n := v.length
  if small : r.source.length ≤ 131072 then
    let sel := selector r small
    let engine := Schedule.scheduled 24 r small (Nat.succ_pos _)
    let tab := engine.build sel (n+1) (n+1)
    let s := Schedule.search 24 r
    unless s == solve r direct && s.all (fun x =>
        x.run r.width r.work.cap [] == some v && x.price == r.charge x.tokens) do
      throw <| IO.userError "solution"
    let mut pool := 0
    let mut rows := 0
    let mut checks := 0
    let mut before := 0
    let mut guard := 0
    let mut after := 0
    let mut compact := 0
    let mut late := 0
    let mut skips := 0
    let mut merges := 0
    for i in [:n] do
      let proposals := sel.expand i (fun j => tab.read [] (j+1))
      let (kept,calls) := (Schedule.firstBack 24 i).audit proposals
      unless kept == tab.read [] (i+1) do throw <| IO.userError "replay"
      rows := rows+kept.length
      pool := pool+proposals.length
      checks := checks+calls.length
      for pair in calls do
        let (x,y) := pair
        let a := Schedule.ordinary i pair
        let b := Merge.effort 24 i x.code y.code
        let c := Schedule.charge 24 i pair
        unless c ≤ b && b ≤ a && c ≤ 73 &&
            Schedule.test 24 i x y == (order i).test x y do throw <| IO.userError "schedule"
        before := before+a
        guard := guard+b
        after := after+c
        compact := compact+Schedule.charge 0 i pair
        late := late+Schedule.charge 73 i pair
        if !(decide (Direct.Back.Better x.back y.back)) then skips := skips+1
        if i ≥ 24 && c > 0 then merges := merges+1
    IO.println s!"{id},{n},{k+1},{pool},{rows},{checks},{before},{guard},{after},{compact},{late},{skips},{merges},{s.length}"
  else throw <| IO.userError "oversize"

end ZFastStudy

def main : IO Unit := do
  IO.println "workload,n,width,proposals,retained,calls,direct,guarded,scheduled,zero_cutoff,high_cutoff,skipped,merges,solutions"
  let data : List Bytes := [[],List.replicate 24 0,
    (List.range 32).map (fun i => UInt8.ofNat (i%5)),
    (List.range 48).map (fun i => UInt8.ofNat ((i*i+i/7)%2)),
    (List.range 64).map (fun i => UInt8.ofNat (i/12)),
    (List.range 89).map (fun i => UInt8.ofNat ((i+i/9)%3))]
  for (v,id) in data.zipIdx do
    for k in [3,7] do ZFastStudy.trial v id k
