import RCompress.Formats.Brotli.Reference.ReferenceMinimum

namespace RCompress.Brotli.Singleton
open Wire Encode

def emptyFile : Shared.File := {lz := []}

theorem builtinSource (s : Standard) : emptyFile.compile s = Brotli.ordinary s := rfl

theorem builtin {s : Standard} {n id : Nat} {out : Bytes}
    (hit : s.dict.Ref n id out) (lo : 4 ≤ n) (hi : n ≤ 24) (nonempty : 0 < out.length) :
    Stream s.context (Brotli.ordinary s) false (encode emptyFile n id out.length) out := by
  have h : SourceHit s false emptyFile n id out :=
    ⟨⟨by decide,Shared.Tables.empty_valid⟩,lo,by omega,_,rfl,.first hit⟩
  obtain ⟨_,_,_,small⟩ := safe h
  have span : id < s.dict.capacity n := Dictionary.available.mp ⟨_,hit⟩
  have wide : s.dict.capacity n ≤ 8355840 := by
    apply Shared.capacity_bound
    have eq : s.dict ∈ emptyFile.tables.dictionaries s := by exact List.mem_cons_self
    exact Shared.Tables.well h.valid.2 eq
  have bound : address emptyFile id ≤ ordinaryMax := by
    simp only [address,emptyFile,List.length_nil,ordinaryMax];omega
  let c := choose (address emptyFile id)
  have regular : c.window = normalWindow := by simp [c,choose,bound]
  have proof : c.Valid (address emptyFile id) := (covered h).1
  have flag : c.window.Valid false := by rw [regular];exact ⟨by decide,by decide⟩
  have win := window_read flag []
  rw [List.append_nil] at win
  rw [← builtinSource]
  refine ⟨_,_,_,_,accept_of_run win,
    .last (.block (Uniform.final_ok nonempty (by omega)) (.commands (dictionaryBlock h proof nonempty))),
    ?_,unpack_pack _⟩
  simp [History.put]

end RCompress.Brotli.Singleton
