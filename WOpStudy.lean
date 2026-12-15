import RCompress.Algorithms.Waves.ByteProgram

open RCompress RCompress.LZ LZ.Wave
namespace WOpStudy

def choices : List Token :=
  [.lit 0,.lit 1,.copy 0 3,.copy 1 0,.copy 1 1,.copy 1 3,.copy 2 3,.copy 3 5,.copy 5 3,.copy 7 9]

def programs : Nat → List (List Token)
  | 0 => [[]]
  | n+1 =>
    let earlier := programs n
    choices.flatMap fun t => earlier.map (t::·)

def run (p : Limits) (name : String) (h : Bytes) (credit n : Nat) : IO Unit := do
  let mut tried := 0
  let mut good := 0
  let mut over := 0
  let mut fields := 0
  let mut total := 0
  let mut peak := 0
  for ts in programs n do
    let old := decode p h ts
    let expected := old.filter (fun xs => xs.length ≤ credit)
    let actual := scalarRead p h credit ts
    let checks := probes p h.length credit ts
    unless actual == expected && (check p h.length credit ts == actual.isSome) &&
        checks ≤ min n (credit+1) do throw <| IO.userError "preflight"
    tried := tried+1
    fields := fields+checks
    if let some out := actual then
      unless out.length == (program ts).length && checks == n do throw <| IO.userError "length"
      good := good+1
      total := total+out.length
      peak := max peak out.length
    else if old.isSome then over := over+1
  IO.println s!"{name},{h.length},{credit},{n},{tried},{good},{over},{tried-good-over},{fields},{total},{peak}"

end WOpStudy

def main : IO Unit := do
  IO.println "profile,preset,credit,tokens,tests,accepted,over_credit,malformed,probes,ops,max_ops"
  for (name,p) in [("tiny",Limits.mk 4 0 5),("match",Limits.mk 6 3 8)] do
    for h in [[],[5],[4,7,8,5]] do
      for credit in [0,3,5,13,32] do
        for n in [:5] do WOpStudy.run p name h credit n
  let large := 2^80
  unless (scalarRead ⟨65536,1,large⟩ [1] 65536 [.copy 1 large]).isNone do
    throw <| IO.userError "before expansion"
