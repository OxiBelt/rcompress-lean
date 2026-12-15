import RCompress.Formats.Container.VarintUnion

open RCompress Wire Varint Varint.Stream Relay

namespace JUnionStudy

def band (n k : Nat) := decide (128^k ≤ n ∧ n < 2*128^k)

def reference (n : Nat) : Nat :=
  if n = 0 then 1 else
  if (List.range 9).any (fun i => band n (i+1)) then 2 else
  if (List.range 9).any (fun i => band (n-2^57) i) then 3 else 0

def inspect (n : Nat) : IO Nat := do
  let word := BitVec.ofNat 64 n
  let r := openWord word
  let actual := match r with
    | none => 0
    | some .reject => 1
    | some (.accept _) => 2
    | some (.need _) => 3
  unless actual == reference n do throw <| IO.userError s!"range {n}"
  if let some state := r then
    let idx := inventory.rank (index state)
    unless pack state == word && idx < inventory.count &&
        gate (inventory.unrank idx) == state do throw <| IO.userError "code"
    match state with
    | .reject => unless n == 0 do throw <| IO.userError "reject"
    | .need bs => unless scanner.feed scanner.start bs == (.need bs,[]) do
        throw <| IO.userError "continuation"
    | .accept (v,bs) => unless field.run bs == some (v,bs.length,[]) do
        throw <| IO.userError "not a field"
  return actual

def run (k : Nat) : IO Unit := do
  let p := 2^k
  let probes := [p,p+1,p-1,2*p-1] ++
    (List.range 2048).map (fun i => p+(i*11400714819323198485+93287)%p)
  let mut counts := #[0,0,0,0]
  for z in probes do
    let tag ← inspect z
    counts := counts.modify tag (·+1)
  IO.println s!"{k},{probes.length},{counts[0]!},{counts[1]!},{counts[2]!},{counts[3]!}"

end JUnionStudy

def main : IO Unit := do
  IO.println "exponent,checks,holes,failure,complete,partial"
  for k in [:64] do JUnionStudy.run k
