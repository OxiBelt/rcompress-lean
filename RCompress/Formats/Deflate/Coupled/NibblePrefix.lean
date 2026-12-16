import RCompress.Formats.Deflate.Coupled.NibbleGate

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

/-- Exact byte grammar after the transmitted header. An end marker
    in the first half leaves four unconstrained high bits. -/
inductive Spells (a : Window) : Bytes → Bytes → Prop where
  | stop {q : Nat} : q < 16 → Spells a [] [fuse 15 q]
  | last {x} : contains a x → Spells a [x] [fuse (offset a x) 15]
  | next {x y xs bs} : contains a x → contains a y → Spells a xs bs →
      Spells a (x::y::xs) (lane a (x,y)::bs)

variable {a : Window} {xs bs : Bytes}

theorem Spells.containsAll (h : Spells a xs bs) : Within a xs := by
  induction h with
  | stop => simp [Within]
  | last ok => simpa [Within] using ok
  | next p q _ ih => exact List.forall_mem_cons.mpr ⟨p,List.forall_mem_cons.mpr ⟨q,ih⟩⟩

theorem Spells.padded (h : Spells a xs bs) :
    ∃ pad : Bits, pad.length < 8 ∧ unpack bs = canonical a xs ++ pad := by
  induction h with
  | @stop q small =>
    refine ⟨high 4 q,by rw [high_length];decide,?_⟩
    rw [unpack_cons,octet_eq (by decide) small]
    simp [canonical]
  | @last x ok =>
    have n := (relative ok).1
    refine ⟨[],by decide,?_⟩
    rw [unpack_cons,octet_eq (by omega) (by decide)]
    simp [canonical]
  | @next x y xs bs p q _ ih =>
    obtain ⟨pad,len,eq⟩ := ih
    have l := (relative p).1
    have r := (relative q).1
    refine ⟨pad,len,?_⟩
    change unpack (fuse (offset a x) (offset a y)::bs) = _
    rw [unpack_cons,octet_eq (by omega) (by omega),eq]
    simp [canonical]

theorem Spells.stream (h : Spells a xs bs) (w : Nat) (hist : Bytes) :
    Stream .complete w hist xs (lead a ++ bs) := by
  obtain ⟨pad,len,eq⟩ := h.padded
  have valid := h.containsAll
  have block : Block .complete w 0 hist true xs ((model a).encode true (xs.map Token.lit)) :=
    .dynamic (header a) ⟨xs.map Token.lit,body_encoding.mpr ⟨ready valid,rfl⟩,
      literals (Fused.policy w) hist xs⟩
  refine ⟨_,pad,.last block,len,?_⟩
  rw [unpack_append,lead,unpack_pack,align_already (by rw [leadLen];omega),eq,
    Learned.Model.encode,payload valid,List.append_assoc]

theorem Spells.consumed (h : Spells a xs bs) :
    bs.length = xs.length/2+1 := by
  induction h with
  | stop | last => simp
  | next _ _ _ ih => simp only [List.length_cons];omega

end RCompress.Deflate.Coupled.Nibble
