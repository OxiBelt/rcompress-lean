import RCompress.Formats.Zstd.Catalogue.CatalogueEcho

namespace RCompress.Zstd.Catalogue

open Dict

variable {c : Contract} {id distance n : Nat} {xs ys : Bytes}

theorem echoReads (ok : Echo.Ready id distance n xs) (r : WindowRule) :
    Describes r (namedFile id distance xs).src
      ((Echo.context id distance xs).value standard.tables) :=
  Dict.pack compact_ok (Echo.legal ok r _)

theorem payloadInjective (left : Echo.Ready id distance n xs)
    (right : Echo.Ready id distance n ys)
    (same : (namedFile id distance xs).src = (namedFile id distance ys).src) : xs = ys := by
  have a := echoReads left .inclusive
  rw [same] at a
  exact congrArg Dictionary.content (a.unique (echoReads right .inclusive))

theorem singleton (ok : Echo.Ready id distance n xs) :
    (∃ s, provision c [namedFile id distance xs] = .ok s) ↔
      Authorizes c id (namedFile id distance xs).src := by
  rw [provisionable,Valid]
  simp only [List.map_cons,List.map_nil,List.nodup_cons,List.not_mem_nil,List.nodup_nil,
    not_false_eq_true,and_self,true_and,List.forall_mem_singleton]
  constructor
  · rintro ⟨d,bind⟩
    have eq := bind.1.unique (echoReads ok c.rule)
    rw [eq] at bind
    exact bind.2.2
  · intro pass
    exact ⟨_,echoReads ok c.rule,Or.inr rfl,pass⟩

theorem substitution (mode : c.scope = .assigned) (protectedId : Reserved id)
    (assignment : c.assignment id = some (namedFile id distance xs).src)
    (left : Echo.Ready id distance n xs) (right : Echo.Ready id distance n ys) :
    (∃ s, provision c [namedFile id distance ys] = .ok s) ↔ xs = ys := by
  rw [singleton right,Authorizes,mode,assignment]
  constructor
  · rintro (absurd|alias|⟨_,eq⟩)
    · contradiction
    · contradiction
    · exact payloadInjective left right (Option.some.inj eq)
  · rintro rfl
    exact Or.inr (Or.inr ⟨rfl,rfl⟩)

end RCompress.Zstd.Catalogue
