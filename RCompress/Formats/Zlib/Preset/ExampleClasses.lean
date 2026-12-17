import RCompress.Formats.Zlib.Preset.OptimalSeparator

namespace RCompress.Zlib.Preset
open Wire LZ

def echo (m : Header) (d : Bytes) := m.bytes ++ envelope d (probe 2) d

theorem three (w : Nat) (lo : 3 ≤ w) (d : Bytes) (size : d.length = 3) :
    Deflate.Stream .complete w d d (probe 2) := by
  rw [exact (by decide : 2 < 32768)]
  change Range (Deflate.Fused.policy w) 3 3 ∧ d.length = 3 ∧ Copy d 3 d
  refine ⟨by simp [Range,Deflate.Fused.policy];omega,size,by decide,by omega,?_⟩
  intro i hi
  rw [List.getElem?_append_left (by omega),show d.length-3+i = i by omega]

theorem echoed {m : Header} (valid : m.Valid) (on : m.preset) (d : Bytes)
    (size : d.length = 3) : Zlib.decode (some d) 3 (echo m d) = some d := by
  have small : 2^8 ≤ m.window := Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)
  rw [echo,fixedInput valid on]
  exact ⟨by omega,rfl,three _ (by omega) d size⟩

theorem oneFile {m : Header} (valid : m.Valid) (on : m.preset) {a b : Bytes}
    (x : a.length = 3) (y : b.length = 3) (same : Adler.digest a = Adler.digest b) :
    echo m a = echo m b ∧ Zlib.decode (some a) 3 (echo m a) = some a ∧
      Zlib.decode (some b) 3 (echo m a) = some b := by
  have eq : echo m a = echo m b := by simp only [echo,envelope,same]
  exact ⟨eq,echoed valid on a x,by rw [eq];exact echoed valid on b y⟩

theorem ambiguous {m : Header} (valid : m.Valid) (on : m.preset) :
    ∃ bs : Bytes, bs.length = 13 ∧ Zlib.decode (some [1,2,1]) 3 bs = some [1,2,1] ∧
      Zlib.decode (some [2,0,2]) 3 bs = some [2,0,2] := by
  have h := oneFile (a := [1,2,1]) (b := [2,0,2]) valid on rfl rfl (by decide +kernel)
  refine ⟨_,?_,h.2⟩
  simp [echo,Header.bytes,size,cost]
  decide +kernel

end RCompress.Zlib.Preset
