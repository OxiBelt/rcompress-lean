import RCompress.Formats.Deflate.Coupled.NibbleWrap

open RCompress Deflate.Coupled.Nibble

def header : Gzip.Header :=
  { base := {flags := 30},extra := [65,66,2,0,7,9],name := [97,98],comment := [75] }

def main : IO Unit := do
  IO.println "origin,output,limit,preset,zlib_ok,gzip_ok,both_members"
  for a in ([0,2,48,139,241] : List Window) do
    for n in [0,1,2,19,42] do
      let xs := (List.range n).map (fun i => restore a (i%15))
      let raw := (store a xs).toList
      let gz := Gzip.wrap header xs raw
      let pair := gz++gz
      for k in [n-1,n,n+n-1,n+n] do
        for preset in [none,some [],some [4,5,6]] do
          let zz := Zlib.wrap preset 3 xs raw
          let z := zlib .two preset k zz
          let g := gzip .biased k gz
          let h := gzip .all k pair
          unless z == Zlib.decode preset k zz && g == Gzip.decode k gz &&
              h == Gzip.decode k pair && z == g && g.isSome == decide (n ≤ k) &&
              h.isSome == decide (2*n ≤ k) && (gzip .two k gz.dropLast).isNone &&
              (zlib .two preset k zz.dropLast).isNone &&
              (preset.isNone || (zlib .two none k zz).isNone) do
            throw <| IO.userError "wrappers"
          IO.println s!"{a.val},{n},{k},{preset.isSome},{z.isSome},{g.isSome},{h.isSome}"
