import RCompress.Formats.Zstd.Catalogue.ParsedCatalogue

namespace RCompress.Zstd.Catalogue

/-- A missing zero slot selects the empty dictionary. No nonzero
    lookup can fall through to the default. -/
def Resolves (c : Contract) (es : List Entry) (id : Nat) (d : Dictionary) :=
  Holds c es id d ∨ (id = 0 ∧ 0 ∉ es.map Entry.slot ∧ d = emptyDictionary)

def lookup (t : Book) (id : Nat) : Option Dictionary :=
  match t[id]? with
  | some d => some d
  | none => if id = 0 then some emptyDictionary else none

variable {c : Contract} {es : List Entry} {t : Book} {id : Nat} {d : Dictionary}

theorem present (hit : compile c es = .ok t) (id : Nat) :
    (∃ d, t[id]? = some d) ↔ id ∈ es.map Entry.slot := by
  obtain ⟨valid,_,table⟩ := complete hit
  constructor
  · rintro ⟨d,ok⟩
    obtain ⟨e,mem,rfl,_⟩ := (table _ _).mp ok
    exact List.mem_map_of_mem mem
  · intro ok
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp ok
    obtain ⟨d,found⟩ := valid.2 e mem
    exact ⟨_,(table _ _).mpr ⟨e,mem,rfl,found⟩⟩

theorem missing (hit : compile c es = .ok t) (id : Nat) :
    t[id]? = none ↔ id ∉ es.map Entry.slot := by
  rw [← present hit]
  cases t[id]? <;> simp

theorem lookupIff (hit : compile c es = .ok t) :
    lookup t id = some d ↔ Resolves c es id d := by
  rw [Resolves,← (complete hit).2.2,← missing hit,lookup]
  cases key : t[id]? with
  | some value =>
    by_cases zero : id = 0
    · subst id;simp [key]
    · simp [zero]
  | none =>
    by_cases zero : id = 0
    · subst id;simp [key,eq_comm]
    · simp [zero]

theorem unique (valid : Valid c es) {other : Dictionary}
    (first : Resolves c es id d) (second : Resolves c es id other) : d = other := by
  obtain ⟨t,hit⟩ := (compiled ..).mpr valid
  exact Option.some.inj ((lookupIff hit |>.mpr first).symm.trans ((lookupIff hit).mpr second))

end RCompress.Zstd.Catalogue
