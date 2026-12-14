import RCompress.Prefix.OpenEquiv
import RCompress.Prefix.CountSeries

namespace RCompress.PrefixCode.Threshold.Enumerate
open Zstd.Huffman

abbrev Signatures (b : Nat) := {xs : List Nat // Legal 10 1 b xs}
abbrev Signature := Signatures 254

/-- Supply a checked numeral for the cardinality. Evaluating the
    branching recurrence at module initialization would visit over
    43 billion leaves in the unrestricted case. -/
def classes : Nat := 43439245624

def numbers (b n : Nat) (pos : 0 < n) (eq : count 10 1 b = n) :
    Numbering (Signatures b) where
  count := n
  positive := pos
  rank xs := rank b xs.val
  unrank i := ⟨_,(decode (r := 10) (p := 1) (b := b)
    (k := i%n) (by rw [eq]; exact Nat.mod_lt _ pos)).1⟩
  bound xs := Nat.lt_of_lt_of_eq (encode xs.property).1 eq
  decode xs := by
    apply Subtype.ext
    dsimp only
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq (encode xs.property).1 eq)]
    exact (encode xs.property).2
  encode i lt := by
    dsimp only
    rw [Nat.mod_eq_of_lt lt]
    exact (decode (r := 10) (p := 1) (b := b) (by rw [eq]; exact lt)).2

def numbering : Numbering Signature :=
  numbers 254 classes (by decide) Series.cardinal

def code (ws : List Nat) := BitVec.ofNat 36 (rank 254 (profile ws))
def expand (v : BitVec 36) := unrank 10 1 254 v.toNat

theorem exact_code {ws : List Nat} (ok : Full ws) : expand (code ws) = profile ws := by
  obtain ⟨bound,back⟩ := encode (legal ok)
  rw [Series.cardinal] at bound
  rw [expand,code,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),back]

theorem realizes {a b : Book} {da db : Bytes} (va : BookSpec a da) (vb : BookSpec b db) :
    code a.widths = code b.widths ↔
      ∀ bs, (a.alphabet.parse bs).isSome = (b.alphabet.parse bs).isSome := by
  rw [same_language va vb]
  constructor
  · intro eq
    have := congrArg expand eq
    rwa [exact_code (from_book va),exact_code (from_book vb)] at this
  · intro eq
    rw [code,code,eq]

/-- Lower bound for every representation, even one that is allowed
    to distinguish different symbol assignments unnecessarily. -/
theorem minimum {n : Nat} (store : Book → BitVec n)
    (preserved : ∀ a b da db, BookSpec a da → BookSpec b db →
      store a = store b → ∀ bs, (a.alphabet.parse bs).isSome = (b.alphabet.parse bs).isSome) :
    36 ≤ n := by
  let representative := fun x : Signature => (reachable x.property).choose
  have real (x : Signature) : ∃ data, BookSpec (representative x) data ∧
      data.length ≤ 108 ∧ profile (representative x).widths = x.val :=
    (reachable x.property).choose_spec
  have injective : ∀ x y : Signature, (store (representative x)).toNat =
      (store (representative y)).toNat → x = y := by
    intro x y same
    obtain ⟨_,vx,_,hx⟩ := real x
    obtain ⟨_,vy,_,hy⟩ := real y
    have obs := preserved _ _ _ _ vx vy (BitVec.eq_of_toNat_eq same)
    exact Subtype.ext (hx.symm.trans (((same_language vx vy).mp obs).trans hy))
  have need : classes ≤ 2^n :=
    numbering.minimum _ injective _ (fun x => (store (representative x)).isLt)
  unfold classes at need
  by_cases le : n ≤ 35
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) le; omega
  · omega

end RCompress.PrefixCode.Threshold.Enumerate
