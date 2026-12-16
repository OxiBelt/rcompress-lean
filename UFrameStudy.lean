import RCompress.Formats.Zstd.Reverse.MergeFrames

open RCompress LZ Zstd Backward Backward.Fuse

def main : IO Unit := do
  IO.println "n,w,sources,frames,compressed,smaller_than_plain,roundtrips,short_refusals"
  for n in [9:11] do
    for w in [3,4,8] do
      let mut frames := 0
      let mut coded := 0
      let mut wins := 0
      for i in [:2^n] do
        let v := (List.range n).map fun j => UInt8.ofNat (i/2^j%2)
        let r := Joined.Request.full v 11 w
        let q := Fuse.Wire.fresh r
        let choices := Fuse.Wire.options Fuse.exhaustive q
        let plain := (selectBlock true v).bytes.length+6
        unless !choices.isEmpty do throw <| IO.userError "existence"
        if choices.any (fun a => (Fuse.Wire.framed r a).1 < plain) then wins := wins+1
        for a in choices do
          frames := frames+1
          if a.isSome then coded := coded+1
          let bytes := Fuse.Wire.frame r a
          unless bytes.length == (Fuse.Wire.framed r a).1 && bytes.length ≤ n+9 &&
              Fuse.Wire.replay q a == some v do throw <| IO.userError "projection"
          for mode in [WindowRule.rfc,.inclusive] do
            unless Zstd.decode (Group.profile mode) n bytes == some v &&
                (Zstd.decode (Group.profile mode) (n-1) bytes).isNone do
              throw <| IO.userError "credit"
      IO.println s!"{n},{w},{2^n},{frames},{coded},{wins},{2*frames},{2*frames}"
