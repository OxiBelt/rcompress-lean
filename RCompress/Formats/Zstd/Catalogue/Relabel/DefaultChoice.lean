import RCompress.Formats.Zstd.Catalogue.Relabel.DictionaryAlias
import RCompress.Formats.Zstd.Catalogue.Relabel.SourceEffect
import RCompress.Formats.Zstd.Catalogue.ValidatedStore

namespace RCompress.Zstd.Catalogue.Relabel

def assign (id : Nat) (src : Source) : Entry :=
  if id = 0 then ⟨0,src⟩ else
    match src with
    | .raw _ data => ⟨id,.raw id data⟩
    | .formatted xs => ⟨id,.formatted (reissue id xs)⟩

def alias (id : Nat) (d : Dictionary) := if id = 0 then d else {d with id}

variable {p q : Contract} {es fs : List Entry} {a : Store p} {b : Store q}
  {id : Nat} {src : Source} {d : Dictionary} {rule : WindowRule}

theorem slotEq (id : Nat) (src : Source) : (assign id src).slot = id := by
  rw [assign.eq_def];split
  · exact Eq.symm ‹_›
  · cases src <;> rfl

theorem aliasEq (old : Describes rule src d) (small : id < 2^32) :
    Describes rule (assign id src).src (alias id d) := by
  rw [assign.eq_def,alias]
  split
  · exact old
  next pos =>
    cases src with
    | raw label data =>
      obtain ⟨_,room,rfl⟩ := old
      exact ⟨small,room,rfl⟩
    | formatted data => exact (dictionaryEffect old (by omega) small).1

theorem installedAt (hit : provision p es = .ok a) {e : Entry} (mem : e ∈ es)
    (ok : Describes p.rule e.src d) :
    chooseDictionary a.settings e.slot = some d := by
  have table := provisionIff.mp hit
  obtain ⟨u,bind⟩ := (complete table).1.2 _ mem
  have eq := bind.1.unique ok
  exact (selectIff table).mpr (Or.inl ⟨_,mem,rfl,eq ▸ bind⟩)

theorem aliasCompatible (left : provision p es = .ok a)
    (right : provision q fs = .ok b) (same : p.rule = q.rule)
    {e : Entry} (old : e ∈ es) (next : assign id e.src ∈ fs) (small : id < 2^32) :
    Equivalent a.settings b.settings e.slot id := by
  obtain ⟨d,ok⟩ := (complete (provisionIff.mp left)).1.2 _ old
  have copy := aliasEq ok.1 small
  rw [same] at copy
  have installed := installedAt right next copy
  rw [slotEq] at installed
  refine ⟨same,d,alias id d,installedAt left old ok.1,installed,?_⟩
  rw [alias];split <;> exact ⟨rfl,rfl⟩

end RCompress.Zstd.Catalogue.Relabel
