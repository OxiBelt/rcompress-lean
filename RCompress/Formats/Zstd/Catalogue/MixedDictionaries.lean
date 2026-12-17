import RCompress.Formats.Zstd.Catalogue.RegistryReport

namespace RCompress.Zstd.Catalogue

variable {c : Contract} {es : List Entry} {s : Store c} {xs ys a b : Bytes}

theorem concatenateFiles (hit : provision c es = .ok s)
    (first : Accepts c es xs a) (second : Accepts c es ys b) :
    Accepts c es (xs++ys) (a++b) :=
  (streamIff hit).mp (stream_join ((streamIff hit).mpr first) ((streamIff hit).mpr second))

theorem twoDictionaries (hit : provision c es = .ok s)
    (first : Accepts c es xs a) (second : Accepts c es ys b)
    (k : Nat) (parts : List Bytes) (same : parts.flatten = xs++ys) :
    s.file k parts = .ok (a++b) ↔ a.length + b.length ≤ k := by
  rw [correct hit,same,and_iff_right (concatenateFiles hit first second),List.length_append]

end RCompress.Zstd.Catalogue
