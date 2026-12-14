import RCompress.Cost.LiteralAlias

namespace RCompress.Zstd.Literals.Short
open Wire

/-- Reconstruct the exact header bits from meaning and bit count. -/
def spell (h : Header) (length : Nat) :=
  if h.kind < 2 then
    if length = 8 then low 2 h.kind ++ [false] ++ low 5 h.size
    else if length = 16 then low 2 h.kind ++ [true,false] ++ low 12 h.size
    else low 2 h.kind ++ [true,true] ++ low 20 h.size
  else
    let f := if !h.four then 0 else if length = 24 then 1 else if length = 32 then 2 else 3
    low 2 h.kind ++ low 2 f ++ low (extent f) h.size ++ low (extent f) h.packed

theorem reproduce {h : Header} {bs : Bits} (ok : BitsSpec h bs) :
    spell h bs.length = bs := by
  cases ok with
  | @coded k n m f lo hi fit left right bound =>
    have values : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by omega
    rcases values with rfl|rfl|rfl|rfl <;> simp [spell,Nat.not_lt.mpr lo,extent]
  | small kind _ | medium kind _ | large kind _ => simp [spell,raw,kind]

theorem unique_width {h : Header} {a b : Bytes} (left : HeaderSpec h a)
    (right : HeaderSpec h b) (eq : a.length = b.length) : a = b := by
  have lengths : (unpack a).length = (unpack b).length := by simp [eq]
  have same : unpack a = unpack b := by rw [← reproduce left,lengths,reproduce right]
  rw [← pack_unpack a,← pack_unpack b,same]

theorem canonical_iff {h : Header} {a : Bytes} (ok : HeaderSpec h a) :
    a = choose h ↔ a.length = width h := by
  rw [← size]
  exact ⟨fun e => congrArg List.length e,unique_width ok (least ok).1⟩

end RCompress.Zstd.Literals.Short
