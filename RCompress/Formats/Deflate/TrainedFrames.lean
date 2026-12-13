import RCompress.Formats.Deflate.TrainedWriter
import RCompress.Formats.Deflate.Interval
import RCompress.Formats.Deflate.Wrapped

namespace RCompress.Deflate.Training
open LZ Wire

structure Source where
  tokens : Bytes → Bytes → List Token
  valid : ∀ h xs, Expands limits h (tokens h xs) xs

def greedy (buckets depth : Nat) : Source :=
  ⟨Graph.encode limits buckets depth,Graph.encode_spec limits buckets depth⟩

def shortest (buckets depth : Nat) : Source :=
  ⟨fun h xs => Shortest.tokens (Shortest.fast h xs buckets depth),
    fun h xs => Shortest.valid (Shortest.fast h xs buckets depth)⟩

def storeSize (n : Nat) := n + 5 * max 1 ((n+65534)/65535)

/-- Dynamic materialization is eager in this baseline. Avoid generating
    both fallback streams and use stored, fixed, dynamic in tie order. -/
def fallback (xs : Bytes) (ts : List Token) :=
  if Packed.bytesFor ts < storeSize xs.length then Packed.block 64 ts else store xs

def pick (xs : Bytes) (ts : List Token) :=
  let dynamic := raw ts
  if dynamic.length < min (Packed.bytesFor ts) (storeSize xs.length) then dynamic
  else fallback xs ts

def compress (parse : Source) (h xs : Bytes) := pick xs (parse.tokens h xs)

variable {xs h : Bytes} {ts : List Token} {k : Nat}

theorem fallback_spec (ok : Expands limits h ts xs) :
    Stream .complete 32768 h xs (fallback xs ts) ∧
    (fallback xs ts).length = min (Packed.block 64 ts).length (store xs).length := by
  have fixed : (Packed.block 64 ts).length = Packed.bytesFor ts := Packed.size _ (fixed_ready ok)
  have plain : (store xs).length = storeSize xs.length := store_size _
  rw [fallback,← fixed,← plain]
  split
  · exact ⟨Packed.wire _ ok _,by omega⟩
  · exact ⟨store_valid ..,by omega⟩

theorem pick_spec (ok : Expands limits h ts xs) :
    Stream .complete 32768 h xs (pick xs ts) ∧
    (pick xs ts).length = min (raw ts).length
      (min (Packed.block 64 ts).length (store xs).length) := by
  obtain ⟨safe,len⟩ := fallback_spec ok
  have fixed : (Packed.block 64 ts).length = Packed.bytesFor ts := Packed.size _ (fixed_ready ok)
  have plain : (store xs).length = storeSize xs.length := store_size _
  simp only [pick,← fixed,← plain]
  split
  · exact ⟨stream ok,by omega⟩
  · exact ⟨safe,by omega⟩

theorem valid (parse : Source) (h xs : Bytes) :
    Stream .complete 32768 h xs (compress parse h xs) :=
  (pick_spec (parse.valid h xs)).1

theorem inflate_best (parse : Source) (bound : xs.length ≤ k) :
    inflate k (compress parse [] xs) = some xs :=
  inflate_iff.mpr ⟨bound,valid ..⟩

theorem baseline (slots depth : Nat) (xs : Bytes) :
    (compress (shortest slots depth) [] xs).length ≤ (Packed.tuned slots depth xs).length := by
  obtain ⟨_,len⟩ := pick_spec ((shortest slots depth).valid [] xs)
  have le := Shortest.no_worse slots depth xs
  change (Packed.block 64 ((shortest slots depth).tokens [] xs)).length ≤ _ at le
  rw [compress,len,(Packed.tuned_exact ..).2]
  omega

def gzip (p : Source) (xs : Bytes) := Gzip.wrap {} xs (compress p [] xs)
def zlib (p : Source) (preset : Option Bytes) (xs : Bytes) :=
  Zlib.wrap preset 2 xs (compress p (preset.getD []) xs)

theorem gzip_ok (p : Source) (bound : xs.length ≤ k) :
    Gzip.decode k (gzip p xs) = some xs :=
  Gzip.decode_iff.mpr ⟨bound,(Gzip.wrap_spec Gzip.default_valid (valid ..)).file⟩

theorem zlib_ok (p : Source) (preset : Option Bytes) (bound : xs.length ≤ k) :
    Zlib.decode preset k (zlib p preset xs) = some xs :=
  Zlib.decode_iff.mpr ⟨bound,Zlib.wrap_valid _ (valid ..)⟩

end RCompress.Deflate.Training
