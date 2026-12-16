import RCompress.Formats.Zstd.Templates.Schedule.Robust.MinimaxCost

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "origin,gain,fee,first,runnerUp,switchPrice,guarantee"
  for a in ([0,2,5,10,19,32,50,79,122,188] : List Origin) do
    let k := credit (some a)
    for gain in [:k+2] do
      let js : List Job := [⟨12+gain,12,[a]⟩]
      let ledger := (Schedule.loop (backward none js)).view
      let f : State → Nat := fun t => (ledger.best t).saved-ledger.common.saved
      let u := peak f
      let low := allowance f
      unless low == min gain (k-gain) && low ≤ 7 do throw <| IO.userError "one"
      IO.println s!"{a.val},{gain},{k},{f u},{second f u},{premium f},{low}"
