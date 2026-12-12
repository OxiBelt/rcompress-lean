import RCompress.Core.Fields

/-!
An alphabet index selects a contiguous integer interval. Low-first extra
bits encode an offset inside it. A last interval can have unused bit
patterns. Validation proves total coverage and unique representation.
-/
namespace RCompress.Wire

structure Band where
  base : Nat
  last : Nat
  width : Nat
  deriving Inhabited, Repr, DecidableEq

namespace Band

def check (lo hi : Nat) : List Band → Bool
  | [] => decide (lo = hi)
  | t :: ts =>
    decide (t.base = lo ∧ lo ≤ t.last ∧ t.last - lo < 2^t.width) &&
    check (t.last + 1) hi ts

def find (x : Nat) : List Band → Nat
  | [] => 0
  | t :: ts => if x ≤ t.last then 0 else find x ts + 1

def selected (table : List Band) (x : Nat) : Band := table[find x table]?.getD default

def tailBits (table : List Band) (x : Nat) : Bits :=
  let b := selected table x
  low b.width (x - b.base)

def parse (table : List Band) (i : Nat) (bs : Bits) : Option (Nat × Bits) := do
  let b ← table[i]?
  let (off, rest) ← readLow b.width bs
  if b.base + off ≤ b.last then some (b.base + off, rest) else none

variable {lo hi x y i : Nat} {b : Band} {ts : List Band} {bs rest : Bits}

theorem check_cons :
    check lo hi (b :: ts) = true ↔
    (b.base = lo ∧ lo ≤ b.last ∧ b.last - lo < 2^b.width) ∧
    check (b.last + 1) hi ts = true := by
  simp [check]

theorem bounds (ok : check lo hi ts = true) : lo ≤ hi := by
  induction ts generalizing lo with
  | nil => simp [check] at ok; omega
  | cons _ _ ih =>
    obtain ⟨⟨_, le, _⟩, tail⟩ := check_cons.mp ok
    have := ih tail
    omega

theorem locate (ok : check lo hi ts = true) (lower : lo ≤ x) (upper : x < hi) :
    ∃ b, ts[find x ts]? = some b ∧ b.base ≤ x ∧ x ≤ b.last ∧ x - b.base < 2^b.width := by
  induction ts generalizing lo with
  | nil => simp [check] at ok; omega
  | cons t ts ih =>
    obtain ⟨⟨base, le, fits⟩, tail⟩ := check_cons.mp ok
    rw [find]
    split
    next hx => exact ⟨t, rfl, by omega, hx, by omega⟩
    next gt => exact ih tail (by omega)

theorem locate_back (ok : check lo hi ts = true) (atIdx : ts[i]? = some b)
    (low : b.base ≤ x) (up : x ≤ b.last) :
    lo ≤ x ∧ x < hi ∧ find x ts = i := by
  induction ts generalizing lo i with
  | nil => simp at atIdx
  | cons t ts ih =>
    obtain ⟨⟨base, le, fits⟩, tail⟩ := check_cons.mp ok
    cases i with
    | zero =>
      simp at atIdx
      subst t
      have := bounds tail
      exact ⟨by omega, by omega, by simp [find, up]⟩
    | succ i =>
      obtain ⟨lt, high, eq⟩ := ih tail atIdx
      exact ⟨by omega, high, by simp [find, eq, show ¬ x ≤ t.last by omega]⟩

theorem find_lt (ok : check lo hi ts = true) (lower : lo ≤ x) (upper : x < hi) :
    find x ts < ts.length := by
  obtain ⟨_, atIdx, _⟩ := locate ok lower upper
  exact (List.getElem?_eq_some_iff.mp atIdx).choose

theorem selected_at (atIdx : ts[find x ts]? = some b) : selected ts x = b := by
  simp [selected, atIdx]

theorem parse_iff (ok : check lo hi ts = true) :
    parse ts i bs = some (x, rest) ↔
    lo ≤ x ∧ x < hi ∧ i = find x ts ∧ bs = tailBits ts x ++ rest := by
  constructor
  · intro e
    unfold parse at e
    obtain ⟨b, idx, next⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨⟨off, suffix⟩, got, result⟩ := Option.bind_eq_some_iff.mp next
    change (if b.base + off ≤ b.last then some (b.base + off, suffix) else none) =
      some (x, rest) at result
    split at result
    next le =>
      cases result
      obtain ⟨lower, upper, index⟩ := locate_back ok idx (Nat.le_add_right ..) le
      refine ⟨lower, upper, index.symm, ?_⟩
      rw [tailBits, selected_at (by rw [index]; exact idx), Nat.add_sub_cancel_left]
      exact (readLow_iff.mp got).2
    next => contradiction
  · rintro ⟨lower, upper, rfl, rfl⟩
    obtain ⟨b, idx, small, big, fits⟩ := locate ok lower upper
    simp [parse, idx, tailBits, selected_at idx, readLow_emit fits, Nat.add_sub_of_le small, big]

theorem find_mono (ts : List Band) (le : x ≤ y) : find x ts ≤ find y ts := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih => rw [find, find]; split <;> split <;> omega

theorem selected_mono (ordered : ts.Pairwise (fun a b => a.width ≤ b.width))
    (ok : check lo hi ts = true) (lower : lo ≤ x) (le : x ≤ y) (upper : y < hi) :
    (selected ts x).width ≤ (selected ts y).width := by
  obtain ⟨a, one, _⟩ := locate ok lower (by omega)
  obtain ⟨b, two, _⟩ := locate ok (by omega) upper
  rw [selected_at one, selected_at two]
  have mono := find_mono ts le
  generalize find x ts = i at one mono
  generalize find y ts = j at two mono
  clear ok
  induction ts generalizing i j with
  | nil => simp at one
  | cons t ts ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp ordered
    cases i with
    | zero =>
      simp at one
      subst t
      cases j with
      | zero => simp at two; subst a; exact Nat.le_refl _
      | succ j => exact head b (List.mem_of_getElem? (i := j) two)
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact ih tail (i := i) (j := j) one two (by omega)

end Band
end RCompress.Wire
