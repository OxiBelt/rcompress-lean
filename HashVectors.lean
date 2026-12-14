import RCompress.StudyBase

/-! Compare the published HighwayHash-256 known answers from the
    upstream test corpus. Input is text. Never compile or execute it. -/
open RCompress Highway

def answer (text : String) : Option (BitVec 64) := do
  let hex ← (text.splitOn "ull").head?
  let octets ← Brotli.unhex hex
  if octets.size = 8 then return load octets.toList.reverse else none

def known (text : String) : Option (Array Word) := do
  let tail ← (text.splitOn "kExpected256[kMaxSize + 1] = {")[1]?
  let block ← (tail.splitOn "};").head?
  let all ← (block.splitOn "0x").drop 1 |>.mapM answer
  if all.length = 260 then some all.toArray else none

def main : IO Unit := do
  let src ← (← IO.getStdin).readToEnd
  let some values := known src | throw <| IO.userError "missing 65 known answers"
  let numbers := (List.range 64).map UInt8.ofNat
  let key := packet (numbers.take 32)
  for n in [:65] do
    let expect : Lanes :=
      ⟨values[4*n]!,values[4*n+1]!,values[4*n+2]!,values[4*n+3]!⟩
    let actual := digest key (numbers.take n)
    unless actual == bytes expect && Ahead.digest key (numbers.take n) == actual do
      throw <| IO.userError s!"mismatch for length {n}, actual {repr (packet actual)}, expected {repr expect}"
  IO.println "matched all 65 HighwayHash-256 known answers in both schedules"
