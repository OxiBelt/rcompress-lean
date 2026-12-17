import RCompress.Formats.Zstd.Catalogue.CatalogueValidity

namespace RCompress.Zstd.Catalogue

variable {c : Contract} {t u : Book} {es : List Entry} {e : Entry} {d : Dictionary}

theorem holdsCons (c : Contract) (e : Entry) (es : List Entry) (k : Nat) (d : Dictionary) :
    Holds c (e::es) k d ↔ (e.slot = k ∧ Binds c e d) ∨ Holds c es k d := by
  simp [Holds]

theorem inserted (ok : Binds c e d) (free : t[e.slot]? = none) (k : Nat) (a : Dictionary) :
    (t.insert e.slot d)[k]? = some a ↔
    t[k]? = some a ∨ e.slot = k ∧ Binds c e a := by
  simp only [Std.TreeMap.getElem?_insert,Nat.compare_eq_eq]
  split
  next same =>
    subst k
    rw [free]
    simp
    exact ⟨fun eq => eq ▸ ok,fun hit => ok.unique hit⟩
  next diff => simp [diff]

theorem installed (hit : install c t es = .ok u) :
    u.size = t.size + es.length ∧
    ∀ k d, u[k]? = some d ↔ t[k]? = some d ∨ Holds c es k d := by
  induction es generalizing t with
  | nil =>
    rw [install] at hit
    cases hit
    simp [Holds]
  | cons e es ih =>
    rw [install] at hit
    cases used : t[e.slot]? with
    | some => simp [used] at hit
    | none =>
      cases found : openEntry c e with
      | error => simp [used,found] at hit
      | ok d =>
        simp only [used,Option.isSome_none,Bool.false_eq_true,↓reduceIte,found] at hit
        obtain ⟨len,lookup⟩ := ih hit
        constructor
        · have empty : ¬ t.contains e.slot := by
            rw [Std.TreeMap.contains_iff_mem,Std.TreeMap.mem_iff_isSome_getElem?,used]
            decide
          rw [len,Std.TreeMap.size_insert,ite_eq_right empty,List.length_cons]
          omega
        · intro k a
          rw [lookup,inserted (openIff.mp found) used,holdsCons,or_assoc]

theorem complete (hit : compile c es = .ok u) :
    Valid c es ∧ u.size = es.length ∧ ∀ k d, u[k]? = some d ↔ Holds c es k d := by
  have result := installed (t := {}) hit
  exact ⟨(compiled ..).mp ⟨_,hit⟩,by simpa using result⟩

end RCompress.Zstd.Catalogue
