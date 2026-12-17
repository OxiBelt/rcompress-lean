import RCompress.Formats.Zstd.Catalogue.Relabel.PreservedHeader

namespace RCompress.Zstd.Catalogue.Relabel

def charge (id : Nat) := Retarget.idWidth (Retarget.idTag id)

def Candidate (h : RawHeader) (id : Nat) (z : RawHeader) :=
  z.Valid ∧ z.desc.unused = false ∧ z.dict = id ∧ z.desc.checksum = h.desc.checksum ∧
  z.desc.single = h.desc.single ∧ z.desc.content = h.desc.content ∧ z.wd = h.wd ∧ z.size = h.size

theorem byteLength (h : RawHeader) :
    h.bytes.length = 5+h.desc.windowBytes+h.desc.dictBytes+h.desc.sizeBytes := by
  simp [RawHeader.bytes,magic]
  omega

theorem difference (h : RawHeader) (id : Nat) :
    (retag h id).bytes.length + h.desc.dictBytes = h.bytes.length + charge id := by
  rw [byteLength,byteLength,(fields h id).2.1,(fields h id).2.2.1,
    (fields h id).2.2.2,charge]
  omega

variable {h z : RawHeader} {id : Nat}

theorem necessary (ok : Candidate h id z) :
    id < 2^32 ∧ charge id ≤ z.desc.dictBytes := by
  rw [← ok.2.2.1]
  exact Retarget.id_minimum (tag := z.desc.dict) ok.1.1.1 ok.1.2.2.1

theorem shortest (old : h.Valid) (small : id < 2^32) :
    Candidate h id (retag h id) ∧ ∀ z, Candidate h id z → (retag h id).bytes.length ≤ z.bytes.length := by
  refine ⟨⟨valid old small,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  intro z yes
  have cost := (necessary yes).2
  obtain ⟨_,_,_,_,single,content,_,_⟩ := yes
  have size : z.desc.sizeBytes = h.desc.sizeBytes := by
    simp [Descriptor.sizeBytes,content,single]
  have win : z.desc.windowBytes = h.desc.windowBytes := by simp [Descriptor.windowBytes,single]
  have eq := difference h id
  rw [byteLength z,size,win]
  rw [byteLength h] at eq
  omega

end RCompress.Zstd.Catalogue.Relabel
