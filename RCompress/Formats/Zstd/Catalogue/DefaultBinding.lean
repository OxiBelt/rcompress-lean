import RCompress.Formats.Zstd.Catalogue.InstalledPolicy

import RCompress.Formats.Zstd.Dict.DictRequest

namespace RCompress.Zstd.Catalogue

variable {c : Contract} {es : List Entry} {t : Book}
  {id : Nat} {d : Dictionary} {src : Source}

theorem defaultIff (hit : compile c es = .ok t) :
    chooseDictionary (installedPolicy c t) 0 = some d ↔
      (∃ src, Entry.mk 0 src ∈ es ∧ Describes c.rule src d ∧ Authorizes c d.id src) ∨
      (0 ∉ es.map Entry.slot ∧ d = emptyDictionary) := by
  rw [selectIff hit,Resolves,Holds]
  simp only [Binds,true_and]
  constructor
  · rintro (⟨⟨slot,src⟩,mem,eq,ok,_,perm⟩|absent)
    · cases eq
      exact .inl ⟨_,mem,ok,perm⟩
    · exact .inr absent
  · rintro (⟨src,mem,ok,perm⟩|absent)
    · exact .inl ⟨_,mem,rfl,ok,.inl rfl,perm⟩
    · exact .inr absent

theorem namedIff (hit : compile c es = .ok t) (pos : id ≠ 0) :
    chooseDictionary (installedPolicy c t) id = some d ↔
      d.id = id ∧ ∃ src, Entry.mk id src ∈ es ∧
        Describes c.rule src d ∧ Authorizes c id src := by
  rw [selectIff hit,Resolves,Holds]
  constructor
  · rintro (⟨⟨slot,src⟩,mem,eq,ok,name,perm⟩|absent)
    · change slot = id at eq
      subst slot
      have same := name.resolve_left pos
      rw [← same] at perm
      exact ⟨same.symm,src,mem,ok,perm⟩
    · exact False.elim (pos absent.1)
  · rintro ⟨rfl,src,mem,ok,perm⟩
    exact .inl ⟨_,mem,rfl,ok,.inr rfl,perm⟩

theorem privateAlias (rule : WindowRule) (window : Nat)
    (ok : Describes rule src d) :
    Binds ⟨window,rule,.localUse,fun _ => none⟩ ⟨0,src⟩ d :=
  ⟨ok,Or.inl rfl,Or.inr (Or.inl rfl)⟩

theorem restrictDefault (valid : Binds c ⟨0,src⟩ d) (profile : c.scope = .strict) :
    ¬ Reserved d.id := by simpa [Authorizes,profile] using valid.2.2

end RCompress.Zstd.Catalogue
