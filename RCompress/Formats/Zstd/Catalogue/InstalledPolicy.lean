import RCompress.Formats.Zstd.Catalogue.ResolutionSpec
import RCompress.Formats.Zstd.Decoder

namespace RCompress.Zstd.Catalogue

def Acknowledged (c : Contract) (id : Nat) :=
  ¬ Reserved id ∨ c.scope = .localUse ∨ (c.scope = .assigned ∧ ∃ src, c.assignment id = some src)

def policy (c : Contract) (f : Nat → Option Dictionary) : Policy where
  maxWindow := c.window
  rule := c.rule
  dictionary := f
  publicUse := decide (c.scope ≠ .localUse)
  registered i := if c.scope = .assigned then (c.assignment i).isSome else false

def installedPolicy (c : Contract) (t : Book) := policy c (fun i => t[i]?)

theorem permitted (c : Contract) (f : Nat → Option Dictionary) (id : Nat) :
    permittedId (policy c f) id ↔ Acknowledged c id := by
  rw [Acknowledged,tiers]
  cases scope : c.scope <;> cases a : c.assignment id <;>
    simp [policy,permittedId,scope,a] <;> grind

variable {c : Contract} {es : List Entry} {t : Book} {id : Nat} {d : Dictionary}

theorem known (bound : Holds c es id d) :
    Acknowledged c id ∧ (id = 0 ∨ id = d.id) := by
  obtain ⟨e,_,eq,input⟩ := bound
  rw [← eq]
  refine ⟨?_,input.2.1⟩
  rcases input.2.1 with zero|alias
  · exact Or.inl (by simp [Reserved,zero])
  · rw [alias]
    rcases input.2.2 with free|arranged|⟨approved,source⟩
    · exact .inl free
    · exact .inr (.inl arranged)
    · exact .inr (.inr ⟨approved,_,source⟩)

theorem selectEq (hit : compile c es = .ok t) (id : Nat) :
    chooseDictionary (installedPolicy c t) id = lookup t id := by
  have zero : Acknowledged c 0 := Or.inl (by simp [Reserved])
  rw [installedPolicy,chooseDictionary,lookup]
  cases found : t[id]? with
  | some d =>
    have bound := (complete hit).2.2 _ _ |>.mp found
    obtain ⟨yes,same⟩ := known bound
    rw [ite_eq_left ((permitted ..).mpr yes)]
    simp [policy,found,same]
  | none =>
    by_cases same : id = 0
    · subst id
      rw [ite_eq_left ((permitted ..).mpr zero)]
      simp [policy,found]
    · split
      · simp [policy,found]
      · simp

theorem selectIff (hit : compile c es = .ok t) :
    chooseDictionary (installedPolicy c t) id = some d ↔ Resolves c es id d := by
  rw [selectEq hit,lookupIff hit]

end RCompress.Zstd.Catalogue
