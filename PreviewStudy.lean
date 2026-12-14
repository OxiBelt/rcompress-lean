import RCompress.StudyBase

open RCompress Zstd Preview

structure Usage where
  tracks : Tracks := noTracks
  frame : Nat := 6
  tried : Nat := 0
  skipped : Nat := 0
  rejected : Nat := 0
  traffic : Traffic := {}

def analyze (u : Usage) (xs : Bytes) (last : Bool) (sources : List Group.Source) : IO Usage := do
  let plain := selectBlock last xs
  let mut limit := plain.payload.length
  let mut next := u.tracks
  let mut accepted := 0
  let mut bytes := 0
  let mut skips := u.skipped
  let mut cuts := u.rejected
  let mut t := u.traffic
  for src in sources do
    let ticket := Preview.propose src u.tracks xs
    let count := ticket.commands.length
    let floor := Quotient.literalSize ticket.lit + Quotient.lower count
    let actual := ticket.render.payload.length
    unless floor ≤ actual && ticket.bytes == actual do throw <| IO.userError "invalid sizing"
    t := {t with
      allCommands := t.allCommands+count, allBytes := t.allBytes+actual, guards := t.guards+1}
    if limit ≤ 2 then skips := skips+1
    else
      t := {t with guards := t.guards+1}
      if limit ≤ floor then cuts := cuts+1
      else t := {t with forecast := t.forecast+count}
    if actual < limit then
      next := ticket.next
      limit := actual
      accepted := count
      bytes := actual
  t := {t with winner := t.winner+accepted, winningBytes := t.winningBytes+bytes}
  return ⟨next,u.frame+3+limit,u.tried+sources.length,skips,cuts,t⟩

def sample (name mode : String) (xs : Bytes) (b : Nat) (sources : List Group.Source) : IO Unit := do
  let mut u := ({} : Usage)
  let mut rest := xs
  let k := Group.turns xs b + 1
  for i in [:k] do
    let (piece,left) := rest.splitAt b
    rest := left
    u ← analyze u piece (i+1 == k) sources
  let t := u.traffic
  unless t.winner ≤ t.forecast && t.forecast ≤ t.allCommands && t.winningBytes ≤ t.allBytes do
    throw <| IO.userError "traffic order"
  let a := t.eager
  let z := t.defer
  let s := t.screened
  let plans := [("eager",a),("defer",z),("screen",s)]
  let surviving := String.intercalate "+" ((Preview.frontier plans).map Prod.fst)
  IO.println s!"{name},{b},{mode},{u.frame},{u.tried},{u.skipped},{u.rejected},{t.allCommands},{t.forecast},{t.winner},{t.allBytes},{t.winningBytes},{t.guards},{a.lookups},{z.lookups},{s.lookups},{a.total 1},{z.total 1},{s.total 1},{surviving}"
  (← IO.getStdout).flush

def file (name : String) (xs : Bytes) : IO Unit := do
  for b in [4096,32768,131072] do
    let s := min 65536 b
    let base := Group.greedy s 16
    let path := Estimate.source 258 s 16
    sample name "priced" xs b [base]
    sample name "dp" xs b [path]
    sample name "portfolio" xs b [path,base]

def main (args : List String) : IO Unit := do
  IO.println "input,width,plan,bytes,proposals,skipped_parse,skipped_pricing,all_q,forecast_q,winner_q,all_payload,winner_payload,guards,eager_reads,defer_reads,screen_reads,eager1,defer1,screen1,frontier"
  if args.isEmpty then
    file "uniform" (List.replicate 4096 0)
    file "alphabet" ((List.range 256).map UInt8.ofNat)
    file "period-13" ((List.range 4096).map fun i => UInt8.ofNat (i%13))
  for path in args do
    file ((System.FilePath.mk path).fileName.getD path) (← IO.FS.readBinFile path).toList
