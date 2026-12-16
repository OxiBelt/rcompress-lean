import RCompress.Formats.Deflate.Coupled.NibbleSuffix

open RCompress Deflate Deflate.Coupled.Nibble

def main : IO Unit := do
  IO.println "origin,pairs,outputs,short_ok,extended_ok,excess_limited"
  for a in ([0,2,45,78,103,111,241] : List Window) do
    for n in [0,1,2,3,8,16,31,62] do
      let prefixBytes := lead a ++ List.replicate n (fuse 4 8)
      let expected := (List.replicate n [restore a 4,restore a 8]).flatten
      let extended := prefixBytes ++ [fuse 15 0,17,42]
      let bad := readStream .complete 32768 [] (2*n+2) prefixBytes
      let ok := readStream .complete 32768 [] (2*n) extended
      let small := readStream .complete 32768 [] (2*n-1) extended
      unless bad.isNone && ok == some (expected,[17,42]) && small.isNone == decide (n > 0) do
        throw <| IO.userError "one-byte extension"
      IO.println s!"{a.val},{n},{expected.length},{bad.isSome},{ok.isSome},{small.isNone}"
