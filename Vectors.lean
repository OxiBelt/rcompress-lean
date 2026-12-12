import RCompress

/-! Small-fixture bridge only. Read bytes from stdin, write bytes to stdout.
    An unsupported stream or exhausted bound fails without returning data. -/
open RCompress

def runVector (args : List String) (xs : Bytes) : Option Bytes := do
  match args with
  | ["zstd-plain"] => some (Zstd.encodePlain xs)
  | ["unzstd-plain", limit] => Zstd.decodePlain Zstd.httpMax (← limit.toNat?) xs
  | ["weights", mode, lanes] =>
    if mode ∈ ["direct","fse"] ∧ lanes ∈ ["one","four"] then
      Experiments.Weights.demo (mode == "direct") (lanes == "four") else none
  | ["repeat-old"] => Experiments.OffsetWire.frame 12 false
  | ["repeat-new"] => Experiments.OffsetWire.frame 12 true
  | ["repeat-source"] => (Experiments.OffsetWire.output 12 false).map Prod.fst
  | ["fixed-encode"] => some (Deflate.greedyFixed [] xs)
  | ["fixed-optimal"] =>
    if xs.length ≤ 12 then some (Deflate.optimalFixed [] xs) else none
  | ["fixed-decode", limit] => Deflate.inflateFixed [] (← limit.toNat?) xs
  | _ => none

def main (args : List String) : IO UInt32 := do
  let xs ← (← IO.getStdin).readBinToEnd
  match runVector args xs.toList with
  | none =>
    IO.eprintln "Invalid command, invalid vector, unsupported scope or resource limit."
    return 1
  | some result =>
    (← IO.getStdout).write ⟨result.toArray⟩
    return 0
