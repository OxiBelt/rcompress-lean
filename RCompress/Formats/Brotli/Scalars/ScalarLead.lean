import RCompress.Formats.Brotli.Transforms

namespace RCompress.Brotli.Scalars

/-- Classification by the fixed leading bits in RFC 9841 §3.1.1.
    The two high bits of every follower are data to preserve. -/
inductive Lead where
  | skip | one | two | three | four
  deriving DecidableEq, BEq, Repr

def lead (x : UInt8) : Lead :=
  let u := x.toNat
  if u / 128 = 0 then .one
  else if u / 32 = 6 then .two
  else if u / 16 = 14 then .three
  else if u / 8 = 30 then .four
  else .skip

def Lead.bytes : Lead → Nat
  | .two => 2
  | .three => 3
  | .four => 4
  | _ => 1

def need (x : UInt8) := (lead x).bytes

theorem classifies (x : UInt8) :
    (lead x = .one ↔ x.toNat < 128) ∧
    (lead x = .two ↔ 192 ≤ x.toNat ∧ x.toNat < 224) ∧
    (lead x = .three ↔ 224 ≤ x.toNat ∧ x.toNat < 240) ∧
    (lead x = .four ↔ 240 ≤ x.toNat ∧ x.toNat < 248) ∧
    (lead x = .skip ↔ (128 ≤ x.toNat ∧ x.toNat < 192) ∨ 248 ≤ x.toNat) := by
  unfold lead
  dsimp only
  repeat' split
  all_goals simp <;> omega

theorem step (x : UInt8) (p : Nat) : (Rewrite.shift p).unit x = need x := by
  rw [Rewrite.unit,need]
  simp only [lead,UInt8.lt_iff_toNat_lt,UInt8.toNat_ofNat]
  repeat' first | rfl | omega | split

theorem range (x : UInt8) : 1 ≤ need x ∧ need x ≤ 4 := by
  rw [← step x 0]
  exact Rewrite.unit_bounds _ _

end RCompress.Brotli.Scalars
