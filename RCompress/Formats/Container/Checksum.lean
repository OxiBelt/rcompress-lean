import RCompress.Pipeline.HighwayAhead

namespace RCompress.Container

/-- A hash is interpreted only under an explicitly supplied HighwayHash
    key. No key is implied by the stream or by the numeric hash type. -/
abbrev HashKey := Option Highway.Lanes

def Matches (key : HashKey) (expected : Option Bytes) (xs : Bytes) :=
  match expected with
  | none => True
  | some value => ∃ k, key = some k ∧ Highway.Digest k xs value

def matchesHash (key : HashKey) (expected : Option Bytes) (xs : Bytes) :=
  match expected with
  | none => true
  | some value =>
    match key with
    | none => false
    | some k => Highway.digest k xs == value

theorem matches_iff (key : HashKey) (expected : Option Bytes) (xs : Bytes) :
    matchesHash key expected xs = true ↔ Matches key expected xs := by
  cases expected <;> cases key <;> simp [matchesHash,Matches,← Highway.digest_iff]

/-- External references must be resolved and checked. A query identifier
    alone does not supply any dictionary bytes. -/
def fetch (key : HashKey) (resolve : Bytes → Option Bytes) (name : Bytes) : Option Bytes := do
  let data ← resolve name
  if matchesHash key (some name) data then some data else none

theorem fetch_iff {key : HashKey} {resolve : Bytes → Option Bytes} {name data : Bytes} :
    fetch key resolve name = some data ↔
      resolve name = some data ∧ Matches key (some name) data := by
  constructor
  · intro ok
    obtain ⟨xs,got,sub⟩ := Option.bind_eq_some_iff.mp ok
    split at sub
    next hit => cases sub;exact ⟨got,(matches_iff ..).mp hit⟩
    next => contradiction
  · rintro ⟨got,ok⟩
    simp only [fetch,got,Option.bind_eq_bind,Option.bind_some,(matches_iff ..).mpr ok,↓reduceIte]

theorem key_required {key : HashKey} {data name : Bytes} (h : Matches key (some name) data) :
    key.isSome ∧ name.length = 32 := by
  obtain ⟨k,rfl,hit⟩ := h
  exact ⟨rfl,by rw [← Highway.digest_iff.mpr hit,Highway.digest_width]⟩

end RCompress.Container
