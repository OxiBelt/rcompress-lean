import Checks.Common

namespace Checks
open RCompress Wire Deflate Deflate.Live LZ

deriving instance BEq for Machine.Cursor
deriving instance BEq for Machine.Result

def refillProblem (xs : Bytes) (limit : Nat) : IO Nat := do
  let p : Machine.Refill.Problem Bool Token := ⟨bodyMachine fixed,limit,⟨false,[]⟩,xs⟩
  let all := p.enumerate 0 xs.length
  let (r,v) := p.measure
  verify "optimal finite schedule" (all.min? == some p.count && p.count == v.calls &&
    v.loaded == p.reach p.count && r == p.reader.feed p.start xs && v.peak ≤ 64)
  return all.length

def checkBody (c : Codes) (ts : List Token) (bytes : Bytes) : IO Unit := do
  let tail : Bytes := [129,255,88,68,101,99,111,100,101,114]
  let stream := bytes ++ tail
  let m := bodyMachine c
  let start : Machine.Cursor Bool := ⟨false,[]⟩
  let expected : Machine.Result Bool Token := .done ts tail
  for k in [0,1,2,4,7,8,64] do
    verify "body tokens and exact suffix" (m.bulk k start stream == expected)
    for i in [:stream.length+1] do
      let r := (m.bulk k start (stream.take i)).follow (m.bulk k) (stream.drop i)
      verify "resumed body" (r == expected)
  for i in [:bytes.length] do
    match m.bulk 8 start (bytes.take i) with
    | .more _ c => verify "partial body" (c.pending.length < 48)
    | _ => throw <| IO.userError "unexpected end or error at proper prefix"

def refills : IO Unit := do
  let mut schedules := 0
  let mut problems := 0
  for xs in Experiments.boundedWords 5 do
    let ts := xs.map (fun b => Token.lit (if b == 0 then 65 else 225))
    let data := fixedBody ts
    for input in [data,data.dropLast,0xff :: data, data ++ [0x7f]] do
      for limit in [1,4,8] do
        schedules := schedules + (← refillProblem input limit)
        problems := problems+1
  let mut seenBad := false
  for b in [:256] do
    let p := bodyMachine fixed
    let start : Machine.Cursor Bool := ⟨false,[]⟩
    let bytes := List.replicate 6 (UInt8.ofNat b)
    let expected := p.feed start bytes
    if let .bad := expected then seenBad := true
    for i in [:7] do
      verify "corrupt body split" ((p.bulk 8 start (bytes.take i)).follow (p.bulk 8)
        (bytes.drop i) == expected)
  verify "invalid patterns" seenBad
  let empty : Machine.Refill.Problem Bool Token :=
    ⟨bodyMachine fixed,8,⟨false,[]⟩,List.replicate 8 0⟩
  verify "seven-byte read ahead" (empty.measure.2.loaded == 8 && empty.measure.2.calls == 1 &&
    empty.measure.1 == .done [] (List.replicate 7 0))
  for ts in [[],[Token.lit 1],[.lit 55,.lit 0,.copy 2 258,.copy 257 257],
      [.lit 0,.lit 255,.copy 32768 257,.copy 16385 227,.copy 1 3]] do
    checkBody fixed ts (fixedBody ts)
    let b := Training.train ts
    checkBody (dynamic b) ts (trainedBody b ts)
  IO.println s!"checked {problems} refill optima against {schedules} paths and all six-byte repeats"

end Checks
