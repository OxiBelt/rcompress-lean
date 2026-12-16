import RCompress.Formats.Zstd.Huffman.Pairs.LiteralReader

open RCompress Wire Zstd Zstd.Huffman Zstd.Huffman.Pairs

def head (kind multi n len : Nat) :=
  pack (low 2 kind ++ low 2 multi ++ low 10 n ++ low 10 len)

def main : IO Unit := do
  IO.println "origin,count,mode,fresh,reuse,suffix_bytes,short_credit,missing_tree"
  let suffix : Bytes := [99,0,8]
  for a in ([0,1,2,48,97,112,113] : List Origin) do
    for n in [6,7,8,9,10,11,19,64] do
      let xs := (List.range n).map (fun i => restore a (i%16))
      for four in [0,1] do
        let data := if four == 1 then parallelWire a xs else forward a xs
        let body := directWeights (weights a) ++ data
        let fresh := head 2 four n body.length ++ body
        let reuse := head 3 four n data.length ++ data
        let some (u,some prior,r) := Pairs.parse none n (fresh++suffix)
          | throw <| IO.userError "fresh"
        let some (v,some retained,t) := Pairs.parse (some prior) n (reuse++suffix)
          | throw <| IO.userError "reuse"
        unless u == xs && v == xs && r == suffix && t == suffix &&
            identify retained == some a && (Pairs.parse none n reuse).isNone &&
            (Pairs.parse none (n-1) fresh).isNone do throw <| IO.userError "transition"
        IO.println s!"{a.val},{n},{four},{fresh.length},{reuse.length},{r.length},false,false"
