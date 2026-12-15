import RCompress.Formats.Container.TradeStream

open RCompress RCompress.Container Placement Trade

namespace TStreamStudy

def incoming (seed i : Nat) : Trade.Cost :=
  ⟨(seed*37+13*i+3)%53,i/2,0⟩

def requests (seed i : Nat) : Trade.Cost :=
  let b := (seed*11+17*i)%71
  ⟨b,i/3,b+i/7⟩

def trial (n m seed : Nat) : IO Unit := do
  let source := (List.range n).map (incoming seed)
  let mut state : Pool := ⟨none,source⟩
  let mut scanned := 0
  let mut charged := 0
  let mut blocked := 0
  let mut history := source
  for i in [0:m] do
    let x := requests seed i
    let opened := state.expose x
    let observed := cheaper opened.best x
    let direct := history.any (fun y => decide (Beats y x))
    unless observed == direct do throw <| IO.userError "minimum"
    let active := source.filter (·.queue ≤ x.queue)
    unless opened.rest == source.drop active.length do throw <| IO.userError "suffix"
    scanned := scanned + history.length
    charged := charged+state.rest.length-opened.rest.length
    if observed then blocked := blocked+1
    state := opened.insert x
    history := x::history
  unless charged+state.rest.length == n do throw <| IO.userError "consumption"
  IO.println s!"{n},{m},{seed},{blocked},{charged},{scanned}"

end TStreamStudy

def main : IO Unit := do
  IO.println "incoming,requests,seed,dominated,consumed,naive_pairs"
  for n in [0,1,3,8,32,64,256] do
    for m in [0,1,2,7,16,32,128,512] do
      for seed in [0,1,2,5] do TStreamStudy.trial n m seed
