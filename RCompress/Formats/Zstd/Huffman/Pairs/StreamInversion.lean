import RCompress.Formats.Zstd.Huffman.Pairs.PairValidity

namespace RCompress.Zstd.Huffman.Pairs
open Wire PrefixCode

theorem exactRead (a : Origin) (n : Nat) (bs : Bytes) :
    read a n bs = readStream (book a).alphabet n bs := by
  apply Option.ext
  intro xs
  rw [stream_exact]
  constructor
  · exact read_sound
  · intro h
    obtain ⟨rfl,yes,rfl⟩ := stream_iff.mp h
    rw [← forward_eq]
    exact round yes

theorem distinct {a : Origin} {xs ys : Bytes} (x : Valid a xs) (y : Valid a ys)
    (len : xs.length = ys.length) :
    forward a xs = forward a ys ↔ xs = ys := by
  refine ⟨fun eq => ?_,by rintro rfl;rfl⟩
  have h := round x
  rw [len,eq,round y] at h
  exact (Option.some.inj h).symm

theorem reencode {a : Origin} {bs xs : Bytes} {n : Nat} (ok : read a n bs = some xs) :
    Valid a xs ∧ xs.length = n ∧ forward a xs = bs := by
  obtain ⟨l,v,h⟩ := stream_iff.mp (read_sound ok)
  exact ⟨v,l,(forward_eq _ _).trans h.symm⟩

theorem requiredBytes {a : Origin} {bs xs : Bytes} {n : Nat}
    (ok : readStream (book a).alphabet n bs = some xs) : bs.length = size n := by
  rw [← exactRead] at ok
  obtain ⟨_,l,e⟩ := reencode ok
  rw [← e,forward_eq,sizeEq,l]

end RCompress.Zstd.Huffman.Pairs
