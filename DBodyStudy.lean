import RCompress.Cost.AliasTotals
import RCompress.Experiments.AliasEdges

open RCompress LZ Wire Deflate Deflate.Variant

namespace DBodyStudy

def options (b : Dynamic.Books) : Nat → List Bits
  | 0 => [emit b.ll b.dd none]
  | n+1 =>
    let heads := if ordinary b == 0 then [alternate b 1] else [standard b 1,alternate b 1]
    (options b n).flatMap fun rest => heads.map (·++rest)

def run (name : String) (b : Dynamic.Books) (n : Nat) : IO Unit := do
  let ts := List.replicate n (Token.copy 1 258)
  let result := shortest b ts
  let candidates := options b n
  let k := 258*n
  let h : Bytes := [65]
  let out := List.replicate k (65 : UInt8)
  let suffix := low 13 3111
  let mut size := 65536
  let mut largest := 0
  let mut strict := 0
  for raw in candidates do
    unless tokens b.ll b.dd (k+1) (raw++suffix) == some (ts,suffix) &&
        expand b.ll b.dd 1 h k (raw++suffix) == some (out,suffix) do
      throw <| IO.userError "decode"
    if (readBody b.ll b.dd (k+1) raw).isSome then strict := strict+1
    size := min size raw.length
    largest := max largest raw.length
  let expected := if n == 0 || ordinary b != 0 then 1 else 0
  unless size == result.length && strict == expected && candidates.contains result &&
      (n == 0 || ((expand b.ll b.dd 0 h k result).isNone &&
         (expand b.ll b.dd 1 [] k result).isNone &&
         (expand b.ll b.dd 1 h (k-1) result).isNone)) do
    throw <| IO.userError "limits"
  for i in [:result.length] do
    unless (expand b.ll b.dd 1 h k (result.take i)).isNone do throw <| IO.userError "prefix"
  IO.println s!"{name},{n},{candidates.length},{strict},{size},{largest},{k}"

end DBodyStudy

def main : IO Unit := do
  IO.println "tree,tokens,assignments,strict,minimum,maximum,output"
  for (name,b) in [("a",Variant.Examples.short284),("b",Variant.Examples.short285),
      ("missing",Variant.Examples.missing285)] do
    for n in [:7] do DBodyStudy.run name b n
