import RCompress.Formats.Shared.Masks.LegalPage
import RCompress.Formats.Shared.Compile

namespace RCompress.Shared.Masks
open Brotli Brotli.Segment Brotli.Segment.Tile

structure Library where
  builtin : Standard
  words : Array WordList
  transforms : Array (Array Transform)

def library (s : Standard) (t : Tables) : Library :=
  ⟨s,(t.words.map Words.expand).toArray,(t.recipes.map Recipes.expand).toArray⟩

namespace Library

def count (l : Library) := l.words.size+1

/-- The last slot names the original built-in words. The total
    definition also agrees with resolve on pre-validation data. -/
def key (l : Library) (b : Binding) := min b.word.toNat l.words.size

def fetch (l : Library) (i : Nat) := (l.words[i]?).getD l.builtin.dict.words

def dict (l : Library) := resolve l.words l.transforms l.builtin

theorem keyBound (l : Library) (b : Binding) : l.key b < l.count := by
  unfold key count;omega

theorem same (l : Library) (b : Binding) : l.fetch (l.key b) = (l.dict b).words := by
  by_cases h : b.word.toNat < l.words.size
  · simp [fetch,key,Nat.min_eq_left (Nat.le_of_lt h),dict,resolve]
  · have big : l.words.size ≤ b.word.toNat := by omega
    simp [fetch,key,Nat.min_eq_right big,dict,resolve,Array.getElem?_eq_none big]

theorem identities (l : Library) {a b : Binding} (eq : l.key a = l.key b) :
    (l.dict a).words = (l.dict b).words := by rw [←same,←same,eq]

theorem builtinAt (l : Library) :
    l.fetch l.words.size = l.builtin.dict.words := by simp [fetch]

theorem entry (s : Standard) (t : Tables) :
    t.map.pairs.map (library s t).dict = t.dictionaries s := rfl

theorem validKey (s : Standard) {t : Tables} (ok : t.Valid) {b : Binding}
    (h : b ∈ t.map.pairs) : (library s t).key b = b.word.toNat := by
  have bound := ((Bindings.resolved ok.2.2).2.2.1 b h).1
  simp [key,library,Nat.min_eq_left bound]

theorem capacity (s : Standard) {t : Tables} (ok : t.Valid) :
    (library s t).count ≤ 65 ∧ t.map.pairs.length ≤ 64 := by
  have bound := ok.1.1
  exact ⟨by simp [count,library];omega,(Bindings.resolved ok.2.2).2.1⟩

end Library

end RCompress.Shared.Masks
