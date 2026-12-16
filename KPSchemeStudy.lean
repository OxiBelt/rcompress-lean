import RCompress.Formats.Zstd.Templates.LiteralScheme

open RCompress Zstd Huffman Templates

def main : IO Unit := do
  IO.println "input,n,base,paired,reuse,fresh,emitted,prior_origin"
  for (name,xs) in [("empty",[]),("constant",List.replicate 128 (48 : UInt8)),
      ("short",[0,1,2,3,4,5]),("digits",(List.range 128).map (fun i => UInt8.ofNat (48+i%10))),
      ("high",(List.range 256).map (fun i => UInt8.ofNat (240+i%16))),
      ("outlier",(List.range 128).map UInt8.ofNat)] do
    for old in [none,some (Pairs.book 48),some (Pairs.book 240)] do
      let b := plain.select old xs
      let candidate := (scheme plain).select old xs
      let some (out,next,suffix) := Pairs.parse old xs.length (candidate.data++[9,11])
        | throw <| IO.userError "parse"
      let some (h,_) := Literals.readHeader candidate.data | throw <| IO.userError "header"
      unless out == xs && suffix == [9,11] && candidate.size ≤ b.size &&
          candidate.data.length == candidate.size &&
          (next.map (·.widths)) == (candidate.next.map (·.widths)) do throw <| IO.userError "policy"
      IO.println s!"{name},{xs.length},{b.size},{candidate.size},{h.kind == 3},{h.kind == 2},{h.kind},{(old.bind Pairs.identify).map (fun a => toString a.val) |>.getD "-"}"
