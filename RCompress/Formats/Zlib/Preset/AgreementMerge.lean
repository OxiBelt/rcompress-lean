import RCompress.Formats.Zlib.Preset.AgreementMeet

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Signature

structure Group where
  representative : Bytes
  code : Nat
  deriving Repr, BEq

namespace Group

def single (d : Bytes) : Group := ⟨d,10⟩

def merge (a b : Group) : Group :=
  ⟨a.representative,min (min a.code b.code) (tag a.representative b.representative)⟩

theorem assoc (a b c : Group) : merge (merge a b) c = merge a (merge b c) := by
  simp only [merge,Group.mk.injEq,true_and]
  have one := triangle a.representative b.representative c.representative
  have two := triangle b.representative a.representative c.representative
  rw [reverse b.representative a.representative] at two
  omega

theorem symmetry (a b : Group) : (merge a b).code = (merge b a).code := by
  simp only [merge,reverse b.representative a.representative]
  omega

theorem idempotent (a : Group) (ok : a.code ≤ 10) : merge a a = a := by
  simp [merge,identical,Nat.min_eq_left ok]

theorem last (a : Group) {b c : Group} :
    merge (merge a b) c = merge (merge a c) b := by
  simp only [merge,Group.mk.injEq,true_and];omega

theorem early (a : Group) (zero : a.code = 0) (b : Group) : merge a b = a := by
  cases a
  simp [merge] at *
  omega

theorem agreement (a b : Group) (t : Nat) :
    t ≤ (merge a b).code ↔
    t ≤ a.code ∧ t ≤ b.code ∧ t ≤ tag a.representative b.representative := by
  rw [merge]
  simp [Nat.le_min]

end Group

end Signature

end RCompress.Zlib.Preset
