import RCompress.Formats.Shared.Masks.SlotLedger

namespace RCompress.Shared.Masks
open Brotli Brotli.Segment Brotli.Segment.Tile

/-- A matrix counts retained prefixes separately for each word-table
    name and length. It need not use a uniform cap across its rows. -/
abbrev Matrix := Nat → Nat → Nat

def requested (l : Library) (x : Need) (j : Nat) :=
  min x.limit (population (l.fetch x.key).depths (j+4))

def Covers (l : Library) (xs : List Need) (a : Matrix) :=
  ∀ x ∈ xs, x.key < l.count → ∀ j, j < 28 → requested l x j ≤ a x.key j

def required (l : Library) (xs : List Need) : Matrix :=
  fun i j => requested l ⟨i,demand xs i⟩ j

def cells (l : Library) (a : Matrix) :=
  ((List.range l.count).map fun i => ((List.range 28).map (a i)).sum).sum

theorem allocated (l : Library) (xs : List Need) : Covers l xs (required l xs) := by
  intro x mem _ j _
  have := includes mem
  change min x.limit _ ≤ min (demand xs x.key) (population (l.fetch x.key).depths (j+4))
  omega

theorem pointwise {l : Library} {xs : List Need} {a : Matrix}
    (h : Covers l xs a) {i j : Nat} (hi : i < l.count) (hj : j < 28) :
    required l xs i j ≤ a i j := by
  by_cases pos : 0 < demand xs i
  · obtain ⟨⟨key,k⟩,mem,eq,lim⟩ := reached pos
    change key = i at eq
    change k = _ at lim
    subst key;subst k
    exact h _ mem hi j hj
  · simp [required,requested,show demand xs i = 0 by omega]

theorem sumBound (n : Nat) {a b : Nat → Nat} (h : ∀ i, i < n → a i ≤ b i) :
    ((List.range n).map a).sum ≤ ((List.range n).map b).sum := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [List.range_succ,List.map_append,List.sum_append]
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem minimum {l : Library} {xs : List Need} {a : Matrix} (h : Covers l xs a)
    (m : Tile.Layout) : slots (allocate m l xs) ≤ cells l a := by
  rw [physical,show footprint l xs = cells l (required l xs) from rfl]
  exact sumBound _ fun _ hi => sumBound _ fun _ hj => pointwise h hi hj

theorem realize (m : Tile.Layout) (l : Library) (xs : List Need) {i j : Nat}
    (hi : i < l.count) (hj : j < 28) :
    (((allocate m l xs)[i]?.getD blank)[j]?.getD #[]).size = required l xs i j := by
  simp only [readPool m l xs hi,Option.getD_some,Page.rows,List.getElem?_toArray,
    List.getElem?_map,List.getElem?_range hj,Option.map_some,Cached.length,required,requested]

end RCompress.Shared.Masks
