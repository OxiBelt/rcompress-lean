import RCompress.Formats.Zstd.Reverse.RepeatShift

open RCompress LZ Zstd Backward

def main : IO Unit := do
  IO.println "length,sources,parses,assignments,aliases,changes"
  for n in [:10] do
    let mut parses := 0
    let mut valid := 0
    let mut aliases := 0
    let mut changes := 0
    for k in [:2^n] do
      let v := (List.range n).map (fun j => UInt8.ofNat (k/2^j%2))
      for ts in LZ.enumerate Group.limits [] v do
        parses := parses+1
        let all := Zstd.assignments Zstd.initial (asks 0 ts)
        if all.length > 1 then aliases := aliases+1
        for (vs,z) in all do
          let path := Backward.fill ts vs
          let key := Backward.compile path
          unless Backward.tokens path == ts && offsets path == vs &&
              List.zip ts (tags path) == path && Backward.run Zstd.initial 0 path == some z &&
              (expand key).Holds 0 Zstd.initial do throw <| IO.userError "tags"
          valid := valid+1
          if vs.any (· ≤ 3) then changes := changes+1
    IO.println s!"{n},{2^n},{parses},{valid},{aliases},{changes}"
