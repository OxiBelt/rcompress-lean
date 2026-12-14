import RCompress.Formats.Zstd.MoveFrame

namespace RCompress.Zstd.Retarget

def disclosureForm (h : Header) :=
  if h.content.isSome then Form.counted else .unknown

theorem metadata {h : Header} {head : Bytes} {n : Nat}
    (tag : HeaderSpec h head) (len : lengthOK h.content n) :
    h.dictionary < 2^32 ∧ (disclosureForm h = .unknown ∨ n < 2^64) := by
  obtain ⟨r,⟨valid,_,id,field⟩,rfl,_⟩ := header_shape.mp tag
  refine ⟨(id_minimum valid.1 id).1,?_⟩
  unfold disclosureForm
  rcases len with absent|value
  · simp [absent]
  · right
    simp only [RawHeader.meaning] at value
    have le : r.desc.sizeBytes ≤ 8 := by
      unfold Descriptor.sizeBytes
      split <;> first | decide | (split <;> decide)
    split at value
    next => contradiction
    next =>
      have eq := Option.some.inj value
      split at eq
      next two =>
        rw [two] at field
        omega
      next =>
        have := Nat.pow_le_pow_right (by decide : 0 < 2)
          (show 8*r.desc.sizeBytes ≤ 64 by omega)
        omega

variable {p : Policy} {g : Goal} {xs out : Bytes} {a : Plan}

theorem Records.bounds (valid : Records p g xs out a) :
    a.request.cap = g.cap ∧ a.request.dict < 2^32 ∧
      (disclosureForm a.original = .unknown ∨ a.request.count < 2^64) := by
  obtain ⟨z,b,t,head,tag,_,_,same,ok,price⟩ := valid
  obtain ⟨q,e,len,max,d,_⟩ := complete ok g
  rw [price,Option.some.injEq] at e
  subst q
  have output := ok.2.2
  cases output with
  | standard _ _ _ n _ =>
    obtain ⟨id,small⟩ := metadata tag n
    exact ⟨max,by rwa [d],by rwa [← same,len]⟩

end RCompress.Zstd.Retarget
