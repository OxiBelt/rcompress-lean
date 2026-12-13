import RCompress.Algorithms.AdaptiveLiterals

namespace RCompress.Zstd.Literals
open Wire Huffman

variable {h : Header} {b : Book} {xs raw : Bytes} {n : Nat}

theorem oneUnique (valid : Stream b.alphabet n xs raw) :
    Supported b.alphabet xs ∧ raw = writeStream b.alphabet xs := by
  obtain ⟨_,bits,ok,rfl⟩ := valid
  obtain ⟨used,rfl⟩ := spelled_iff.mp ok
  exact ⟨used,rfl⟩

theorem fourUnique (valid : Four b.alphabet n xs raw) :
    Supported b.alphabet xs ∧ raw = writeFour b.alphabet xs := by
  have total := valid.length
  cases valid with
  | @streams a c d s1 s2 s3 s4 x y z w _ f1 f2 f3 u v t q =>
    have xx := u.1
    have yy := v.1
    have zz := t.1
    obtain ⟨h1,rfl⟩ := oneUnique u
    obtain ⟨h2,rfl⟩ := oneUnique v
    obtain ⟨h3,rfl⟩ := oneUnique t
    obtain ⟨h4,rfl⟩ := oneUnique q
    constructor
    · simp only [Supported,List.forall_mem_append];exact ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩
    · obtain ⟨_,rfl⟩ := leField_iff.mp f1
      obtain ⟨_,rfl⟩ := leField_iff.mp f2
      obtain ⟨_,rfl⟩ := leField_iff.mp f3
      have front (a b : Bytes) (len : a.length = chunk n) :
          (a ++ b).take (chunk n) = a ∧ (a ++ b).drop (chunk n) = b := by
        rw [← len,List.take_left,List.drop_left];simp
      have mix : 2*chunk n = chunk n + chunk n := by omega
      have endAt : 3*chunk n = chunk n + chunk n + chunk n := by omega
      rw [writeFour,total]
      simp only [List.append_assoc,Nat.zero_mul,Nat.one_mul,List.drop_zero,mix,
        endAt,← List.drop_drop,(front x _ xx).1,(front x _ xx).2,(front y _ yy).1,
        (front y _ yy).2,(front z _ zz).1,(front z _ zz).2,joinFour]

theorem Streams.canonical (ok : Streams h b xs raw) :
    Supported b.alphabet xs ∧ raw = packStreams b h.four xs := by
  unfold Streams at ok
  rw [packStreams]
  split at ok
  next yes => rw [ite_eq_left yes];exact fourUnique ok
  next no => rw [ite_eq_right no];exact oneUnique ok

theorem fields (ok : HeaderSpec h raw) (coded : 2 ≤ h.kind) :
    Encodable h.size h.packed h.four ∧ fee h.size ≤ raw.length := by
  have len := unpack_length raw
  unfold HeaderSpec at ok
  generalize unpack raw = bits at len ok
  cases ok with
  | small lt _ | medium lt _ | large lt _ => exact False.elim (Nat.not_lt.mpr coded lt)
  | @coded k n m f _ _ lim plain data option =>
    have choices : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by omega
    simp only [List.length_append,low_length] at len
    rcases choices with rfl|rfl|rfl|rfl <;>
      simp [extent,Encodable,fee] at len plain data option ⊢ <;>
      split <;> first | omega | (split <;> omega)

end RCompress.Zstd.Literals
