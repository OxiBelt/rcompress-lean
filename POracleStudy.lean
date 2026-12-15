import RCompress.Algorithms.Waves.DirectOracle

open RCompress LZ LZ.Wave Joint

namespace POracleStudy

def tariff : Tariff Bool Bool where
  initial := false
  offers t s := match t with
    | .lit b => [⟨false,false,if s then 3 else 5+b.toNat⟩]
    | .copy d _ => [⟨false,false,5+d⟩,⟨true,true,6+d⟩]
  finish s := if s then none else some 2

def data : Nat → List Bytes
  | 0 => [[]]
  | n+1 => (data n).flatMap fun xs => [0::xs,1::xs]

def test (n cap : Nat) : IO Unit := do
  let p : Limits := ⟨8,3,258⟩
  let h : Bytes := [0,1,0,1]
  let mut queries := 0
  let mut parses := 0
  let mut raw := 0
  let mut codes := 0
  let mut retained := 0
  let mut mixed := 0
  for v in data n do
    let paths := LZ.enumerate p h v
    for w in [2,3,5] do
      let full := Oracle.raw tariff paths w cap
      let oracle := Oracle.pareto full
      let mut projected := []
      for ts in paths do
        unless LZ.decode p h ts == some v do throw <| IO.userError "path"
        if cap < Rebase.required ts then continue
        let options := Oracle.spellings tariff ts
        for bits in options do
          projected := (bits,(Direct.Back.priceOf w cap ts).price) :: projected
        codes := codes+options.length
      let other := Oracle.pareto projected
      unless oracle.length == other.length && oracle.all other.contains do
        throw <| IO.userError "projection"
      queries := queries+1
      parses := parses+paths.length
      raw := raw+full.length
      retained := retained+oracle.length
      if oracle.length > 1 then mixed := mixed+1
  IO.println s!"{n},{cap},{queries},{parses},{raw},{codes},{retained},{mixed}"

end POracleStudy

def main : IO Unit := do
  IO.println "length,history,queries,parses,product,code_prices,frontier,multi_point"
  for n in [:6] do
    for c in [0,1,2,4,8] do POracleStudy.test n c
