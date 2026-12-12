import RCompress

open RCompress

def check (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw <| IO.userError s!"failed {label}"

def costs : IO Unit := do
  let a : Cost := ⟨10, 4, 2⟩
  let b : Cost := ⟨12, 2, 4⟩
  check "serial composition" (a.thenDo b == ⟨22, 6, 4⟩)
  check "incomparable costs" (decide (¬a.NoWorse b ∧ ¬b.NoWorse a))
  IO.println "cost checks passed"

open RCompress.LZ

def streaming : IO Unit := do
  let p : Limits := ⟨4, 3, 258⟩
  let h : Bytes := [9, 8, 1, 2]
  let ts : List Token := [.copy 2 7, .lit 3, .copy 4 5]
  let out : Bytes := [1,2,1,2,1,2,1,3,1,2,1,3,1]
  check "overlap, literal and history boundary" (decode p h ts == some out)
  let initial := start p h out.length
  for i in [:ts.length + 1] do
    let result := chain (feed p initial (ts.take i)) fun s =>
      chain (feed p s []) fun s' => feed p s' (ts.drop i)
    match result with
    | .ok (actual, s) =>
      check "token split" (actual == out && s == ⟨[2,1,3,1], 0⟩)
    | .error e => throw <| IO.userError s!"unexpected fault {repr e}"
  for t in [Token.copy 0 3, .copy 5 3, .copy 1 0, .copy 3 2, .copy 1 259] do
    match advance p (start p (0 :: h) 300) t with
    | .error .invalid => pure ()
    | _ => throw <| IO.userError s!"accepted invalid {repr t}"
  match feed p (start p h (out.length - 1)) ts with
  | .error .outputLimit => pure ()
  | _ => throw <| IO.userError "output limit"
  match advance p initial (.copy 0 (2^48)) with
  | .error .outputLimit => pure ()
  | _ => throw <| IO.userError "limit precedence"
  check "missing history" ((decode p [] [.copy 1 3]).isNone)
  check "maximum length" (decode p [42] [.copy 1 258] == some (List.replicate 258 42))
  IO.println "overlap, malformed tokens, bounds and token splits passed"

open RCompress.Experiments

def oracleChecks : IO Unit := do
  let cases := boundedWords 10
  check "binary word coverage" (cases.length == 2047)
  let mut losses := 0
  let mut count := 0
  for s in cases do
    let all := enumerate small [] s
    count := count + all.length
    check "oracle agreement" (all.all fun ts => decode small [] ts == some s)
    let bits := simpleBits (best small [] s simpleBits)
    check "minimum" (all.all fun ts => bits ≤ simpleBits ts)
    if gap s > 0 then losses := losses + 1
  check "parse count" (count == 14801)
  check "greedy losses" (losses == 102)
  check "first greedy gap" (gap trap == 8)
  let a : Cost := ⟨12, 1, 1⟩
  let b : Cost := ⟨8, 4, 1⟩
  let c : Cost := ⟨12, 4, 1⟩
  check "frontier" (frontier [a, b, a, c] == [a,b])
  IO.println s!"oracle passed {cases.length} words, {count} parses, {losses} greedy losses"

open RCompress.Wire

def bitChecks : IO Unit := do
  let xs : List UInt8 := [0x80,0x01,0xfe,0x7f,0x81]
  for x in [:256] do
    let b := UInt8.ofNat x
    check "octet" (pack (unpack [b]) == [b])
    check "MSB-first" (readHigh 8 (high 8 x ++ [true]) == some (x,[true]))
    check "LSB-first" (readLow 8 (low 8 x ++ [false]) == some (x,[false]))
  check "wire packing" (pack (low 3 3 ++ high 8 0x71 ++ high 7 0) == [0x73,0x04,0x00])
  for k in [:8] do
    let bits := low k 85
    for n in [:6] do
      let input := xs.take n
      let full := bits ++ unpack input
      for w in [:50] do
        check "buffer semantics" (Reservoir.observe ((Reservoir.ofBits bits).request input w) ==
          readLow w full)
        check "end padding" (unpack (pack (full.take w)) == align (full.take w))
        check "combined fields" (joined (w/3) (w-w/3) full == sequential (w/3) (w-w/3) full)
  IO.println "bit order, octets, buffer and field fusion passed"

def main : IO Unit := do
  costs
  streaming
  bitChecks
  oracleChecks
