import RCompress.Formats.Zstd.Catalogue.SourceBinding

import Std

namespace RCompress.Zstd.Catalogue

abbrev Book := Std.TreeMap Nat Dictionary

def Valid (c : Contract) (es : List Entry) :=
  (es.map Entry.slot).Nodup ∧ ∀ e ∈ es, ∃ d, Binds c e d

def Fresh (t : Book) (es : List Entry) := ∀ e ∈ es, t[e.slot]? = none

def Holds (c : Contract) (es : List Entry) (id : Nat) (d : Dictionary) :=
  ∃ e ∈ es, e.slot = id ∧ Binds c e d

def install (c : Contract) (t : Book) : List Entry → Except SetupError Book
  | [] => .ok t
  | e::es =>
    if t[e.slot]?.isSome then .error (.duplicate e.slot) else
    match openEntry c e with
    | .error f => .error f
    | .ok d => install c (t.insert e.slot d) es

def compile (c : Contract) (es : List Entry) := install c {} es

variable {c : Contract} {t : Book} {es : List Entry} {e : Entry}

theorem validCons :
    Valid c (e::es) ↔ e.slot ∉ es.map Entry.slot ∧ (∃ d, Binds c e d) ∧ Valid c es := by
  simp only [Valid,List.forall_mem_cons,List.map_cons,List.nodup_cons]
  grind

theorem freshInsert (e : Entry) (d : Dictionary) (t : Book) (es : List Entry) :
    Fresh (t.insert e.slot d) es ↔ e.slot ∉ es.map Entry.slot ∧ Fresh t es := by
  simp only [Fresh,Std.TreeMap.getElem?_insert,Nat.compare_eq_eq,List.mem_map]
  constructor
  · intro ok
    constructor
    · rintro ⟨a,mem,eq⟩
      have := ok a mem
      simp [eq] at this
    · intro a mem
      have hit := ok a mem
      split at hit
      · contradiction
      · exact hit
  · rintro ⟨distinct,ok⟩ a mem
    split
    next eq => exact False.elim (distinct ⟨a,mem,eq.symm⟩)
    next => exact ok a mem

theorem installIff (c : Contract) (t : Book) (es : List Entry) :
    (∃ u, install c t es = .ok u) ↔ Valid c es ∧ Fresh t es := by
  induction es generalizing t with
  | nil => simp [install,Valid,Fresh]
  | cons e es ih =>
    rw [install,validCons,Fresh,List.forall_mem_cons]
    cases used : t[e.slot]? with
    | some d => simp
    | none =>
      cases found : openEntry c e with
      | error f => simp [← openIff,found]
      | ok d =>
        simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte,ih,freshInsert,
          ← openIff,found,Except.ok.injEq]
        unfold Fresh
        grind

theorem compiled (c : Contract) (es : List Entry) :
    (∃ t, compile c es = .ok t) ↔ Valid c es := by
  rw [compile,installIff]
  simp [Fresh]

end RCompress.Zstd.Catalogue
