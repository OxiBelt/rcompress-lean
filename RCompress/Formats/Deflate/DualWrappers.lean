import RCompress.Formats.Deflate.DualGzip
import RCompress.Formats.Deflate.DualZlib

namespace RCompress.Deflate.Variant.Dual
open LZ Wire

def compressGzip (src : Training.Source) (h : Gzip.Header) (out : Bytes) :=
  member h out (src.tokens [] out)

def compressZlib (src : Training.Source) (d : Option Bytes) (level : Nat) (out : Bytes) :=
  stream d level out (src.tokens (d.getD []) out)

def series (src : Training.Source) (h : Gzip.Header) (chunks : List Bytes) :=
  chunks.flatMap (compressGzip src h)

variable {h : Gzip.Header} {out : Bytes} {k : Nat} {chunks : List Bytes}

theorem gzip_round (src : Training.Source) (ok : h.Valid) (cap : out.length ≤ k) :
    allMembers k (compressGzip src h out) = some out :=
  gz_exact ok (src.valid [] out) cap

theorem zlib_round (src : Training.Source) (d : Option Bytes) (level : Nat)
    (cap : out.length ≤ k) (suffix : Bytes) :
    (zlib d).check k (compressZlib src d level out++suffix) = some (out,suffix) :=
  zz_receive level (src.valid _ _) cap _

theorem combined (src : Training.Source) (ok : h.Valid) (chunks : List Bytes) :
    Many chunks.flatten (series src h chunks) := by
  induction chunks with
  | nil => exact .empty
  | cons x xs ih =>
    exact .join (gz_word ok (src.valid [] x)) ih

theorem series_exact (src : Training.Source) (ok : h.Valid) (nonempty : chunks ≠ [])
    (budget : chunks.flatten.length ≤ k) :
    allMembers k (series src h chunks) = some chunks.flatten := by
  have wire := combined src ok chunks
  refine all_iff.mpr ⟨?_,budget,wire⟩
  cases chunks with
  | nil => contradiction
  | cons x xs =>
    have lo : 20 ≤ (compressGzip src h x).length := min_size (gz_word ok (src.valid [] x))
    apply List.ne_nil_of_length_pos
    rw [series,List.flatMap_cons,List.length_append];omega

end RCompress.Deflate.Variant.Dual
