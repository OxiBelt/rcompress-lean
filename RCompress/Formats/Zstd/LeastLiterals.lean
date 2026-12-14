import RCompress.Formats.Zstd.LiteralEncode

namespace RCompress.Zstd.Literals.Short
open Wire

def choose (h : Header) :=
  if h.kind < 2 then rawHeader h.kind h.size else header h.kind h.size h.packed h.four

def width (h : Header) :=
  if h.kind < 2 then
    if h.size < 32 then 1 else if h.size < 4096 then 2 else 3
  else if !h.four || max h.size h.packed < 1024 then 3
  else if max h.size h.packed < 16384 then 4 else 5

theorem size (h : Header) : (choose h).length = width h := by
  obtain ⟨k,n,m,f⟩ := h
  simp only [choose,width]
  split
  next =>
    rw [rawHeader]
    split
    · rw [pack_length];simp
    · split <;> rw [pack_length] <;> simp
  next =>
    cases f <;> simp [header,format,pack_length,extent]
    split <;> simp
    split <;> simp

theorem plain {k n : Nat} (kind : k < 2) (ok : n < 1048576) :
    HeaderSpec (raw k n) (choose (raw k n)) := by
  have left : (raw k n).kind < 2 := kind
  rw [choose,ite_eq_left left]
  change HeaderSpec (raw k n) (rawHeader k n)
  rw [rawHeader]
  split
  · exact (BitsSpec.small kind (by omega)).pack
  split
  · exact (BitsSpec.medium kind (by omega)).pack
  · exact (BitsSpec.large kind ok).pack

theorem representable {h : Header} {bs : Bits} (ok : BitsSpec h bs) :
    HeaderSpec h (choose h) := by
  cases ok with
  | small kind bound | medium kind bound | large kind bound => exact plain kind (by omega)
  | @coded k n m f lo hi range a b extra =>
    rw [choose,ite_eq_right (Nat.not_lt.mpr lo)]
    apply coded_header lo hi
    have vals : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by omega
    rcases vals with rfl|rfl|rfl|rfl <;>
      simp [extent,Encodable] at a b extra ⊢ <;> omega

end RCompress.Zstd.Literals.Short
