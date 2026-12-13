import RCompress.Experiments.Wrappers

namespace RCompress.Gzip.Errata

def apollo (data : Bytes) : Subfield := ⟨0x41,0x70,data⟩

theorem eid7517 (data : Bytes) (fits : data.length < 65536) (rest : Bytes) :
    readSubfield ((apollo data).bytes ++ rest) = some (apollo data,rest) ∧
      readSubfield ((apollo data).bytes ++ rest) ≠ some (⟨0x41,0x50,data⟩,rest) := by
  have hit := (subfield_iff (s := apollo data) (rest := rest)
    (xs := (apollo data).bytes++rest)).mpr ⟨⟨by change (0x70 : UInt8) ≠ 0;decide,fits⟩,rfl⟩
  refine ⟨hit,?_⟩
  rw [hit]
  intro no
  have h := congrArg Subfield.second (Prod.mk.inj (Option.some.inj no)).1
  exact (by decide : (0x70 : UInt8) ≠ 0x50) h

/-- The member reader skips unrecognized subfields. An uppercase P
    simply names a different identifier. -/
def other := { Experiments.Wrappers.metadata with extra := (Subfield.mk 0x41 0x50 [1,2,3]).bytes }

theorem differentIDs :
    other.Valid ∧ other.extra ≠ Experiments.Wrappers.metadata.extra := by
  unfold Header.Valid Base.Valid Extra Text
  decide +kernel

theorem both (tail : Bytes) :
    readHeader (other.bytes++tail) = some (other,tail) ∧
    readHeader (Experiments.Wrappers.metadata.bytes++tail) = some (Experiments.Wrappers.metadata,tail) :=
  ⟨read_iff.mpr ⟨differentIDs.1,rfl⟩,read_iff.mpr ⟨Experiments.Wrappers.metadata_valid,rfl⟩⟩

end RCompress.Gzip.Errata
