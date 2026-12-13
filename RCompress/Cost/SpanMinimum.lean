import RCompress.Algorithms.Credit.SpanCapsule
import RCompress.Core.Numbering
import RCompress.Core.Bytes

namespace RCompress.LZ.Credit

variable {p : Limits} {ts : List Token} {h x : Bytes}

theorem restore (valid : Expands p h ts x) :
    Expands p (inflate ts (pack ts h)) ts x := by
  have room := (possible.mp ⟨_,valid⟩).2.1
  have eq := Nat.le_of_eq (inflate_size ts (pack ts h)).symm
  exact (same_iff valid _).mpr ⟨eq,(sameKeys room eq).mp (onto (pack_size ts h)).symm⟩

theorem exactly (valid : Expands p h ts x) (g : Bytes) (size : (bill ts).seed ≤ g.length) :
    decode p g ts = some x ↔ pack ts h = pack ts g := by
  rw [decode_iff,same_iff valid,and_iff_right size,
    sameKeys (possible.mp ⟨_,valid⟩).2.1 size]

def bits (ts : List Token) := 8*(indices ts).length

def word (ts : List Token) (a : BitVec (bits ts)) :=
  inflate ts (Wire.little (indices ts).length a.toNat)

theorem word_live (valid : Expands p h ts x) (a : BitVec (bits ts)) :
    ∃ y, Expands p (word ts a) ts y := by
  obtain ⟨ok,_,high⟩ := possible.mp ⟨_,valid⟩
  exact possible.mpr ⟨ok,Nat.le_of_eq (inflate_size ..).symm,high⟩

theorem separates (a b : BitVec (bits ts)) {y : Bytes}
    (left : Expands p (word ts a) ts y)
    (right : Expands p (word ts b) ts y) : a = b := by
  have eq := (sameKeys (possible.mp ⟨_,left⟩).2.1
    (possible.mp ⟨_,right⟩).2.1).mpr ((iff_same left right).mp rfl)
  rw [word,word,onto (Wire.little_length ..),onto (Wire.little_length ..)] at eq
  have e := congrArg (fun xs => Wire.value (Wire.unpack xs)) eq
  simp only [Wire.unpack_little,Wire.value_low (show a.toNat < 2^(8*(indices ts).length) from a.isLt),
    Wire.value_low (show b.toNat < 2^(8*(indices ts).length) from b.isLt)] at e
  exact BitVec.eq_of_toNat_eq e

/-- The parse, policy and required history size are supplied for free.
    No extra channel reveals the byte values of the history. -/
theorem minimum (valid : Expands p h ts x)
    (save : Bytes → Nat) (openKey : Nat → Option Bytes) (capacity : Nat)
    (small : ∀ h : Bytes, h.length = (bill ts).seed → save h < capacity)
    (exact : ∀ h : Bytes, h.length = (bill ts).seed → ∀ y, Expands p h ts y →
      openKey (save h) = some y) : 2^(bits ts) ≤ capacity := by
  apply (Numbering.word (bits ts)).minimum (fun a => save (word ts a)) _ capacity
    (fun _ => small _ (inflate_size ..))
  intro a b same
  obtain ⟨u,l⟩ := word_live valid a
  obtain ⟨v,r⟩ := word_live valid b
  have left := exact _ (inflate_size ..) _ l
  have right := exact _ (inflate_size ..) _ r
  unfold word at same
  rw [same,right] at left
  obtain rfl := Option.some.inj left
  exact separates _ _ l r

theorem attained (valid : Expands p h ts x) :
    let n := Wire.value (Wire.unpack (pack ts h))
    n < 2^(bits ts) ∧ decode p (inflate ts (Wire.little (indices ts).length n)) ts = some x := by
  have e := Wire.unpack_length (pack ts h)
  rw [pack_size] at e
  dsimp only
  refine ⟨?_,?_⟩
  · rw [bits,← e]
    exact Wire.value_bound _
  · rw [Wire.little,← e,Wire.low_value,Wire.pack_unpack]
    exact decode_iff.mpr (restore valid)

end RCompress.LZ.Credit
