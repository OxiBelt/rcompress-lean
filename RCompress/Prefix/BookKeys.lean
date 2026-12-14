import RCompress.Prefix.FlatCounts
import RCompress.Formats.Zstd.Huffman.WidthStream

namespace RCompress.PrefixCode.Threshold.Slice.Packed
open Wire Narrow Zstd.Huffman

def prepare (B w : Nat) := compact (table (direct B w 8))

def key (flat : Flat) (B n : Nat) (book : Book) :=
  BitVec.ofNat n (save (access flat B) 0 B (profile book.widths))

def useKey {n : Nat} (flat : Flat) (B limit : Nat) (id : BitVec n) :=
  (load (access flat B) B limit id.toNat).map Threshold.next

variable {flat : Flat} {B w n : Nat} {book : Book}

theorem restore (cap : Covers B w) (built : prepare B w = some flat)
    {limit : Nat} (eq : Enumerate.count 10 1 B = limit) (fits : limit ≤ 2^n)
    (full : Full book.widths) (valid : Legal 10 1 B (profile book.widths)) :
    useKey flat B limit (key flat B n book) = some (Validation.compile book) := by
  have spec := accurate cap built
  have live : Reach 0 (B-B) (2*1) := by rw [Nat.sub_self]; exact .root (by decide)
  have le := (Enumerate.encode valid).1
  have room : save (access flat B) 0 B (profile book.widths) < 2^n := by
    rw [save_eq spec valid (by decide) live (Nat.le_refl _)]
    omega
  rw [useKey,key,BitVec.toNat_ofNat,Nat.mod_eq_of_lt room,
    roundtrip spec eq valid,Option.map_some,Validation.compile,ite_eq_left full]

theorem unrestricted (built : prepare 254 36 = some flat)
    {data : Bytes} (ok : BookSpec book data) :
    useKey flat 254 43439245624 (key flat 254 36 book) = some (Validation.compile book) :=
  restore covers_all built Series.cardinal (by decide) (from_book ok) (legal (from_book ok))

theorem restricted (built : prepare 127 32 = some flat) (ok : Direct.Available book) :
    useKey flat 127 3105072736 (key flat 127 32 book) = some (Validation.compile book) := by
  obtain ⟨_,wire⟩ := Direct.wire ok
  exact restore covers_direct built Series.direct_count (by decide) (from_book wire) (Direct.legal ok)

end RCompress.PrefixCode.Threshold.Slice.Packed
