import RCompress.Formats.Zstd.Reverse.CommandBudget

open RCompress Zstd Zstd.Backward Floor

def main : IO Unit := do
  IO.println "budget,k,least,next,one_byte,two_bytes,three_bytes"
  let edge := leastBytes 32512
  for b in [:131073] do
    let k := capacity b
    unless (k == 0 || leastBytes k ≤ b) && b < leastBytes (k+1) do
      throw <| IO.userError "inverse"
    if b ≤ 16 || (200 ≤ b && b ≤ 217) || (edge-7 ≤ b && b ≤ edge+7) ||
        b == 131072 then
      IO.println s!"{b},{k},{leastBytes k},{leastBytes (k+1)},{min 127 (limit b 1)},{min 32511 (limit b 2)},{limit b 3}"
