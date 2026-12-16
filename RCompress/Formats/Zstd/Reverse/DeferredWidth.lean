import RCompress.Formats.Zstd.Reverse.DeferredPack
import RCompress.Core.Bytes

namespace RCompress.Zstd.Backward.Deferred
open LZ

instance (s : Pattern) (cap : Nat) : Decidable (s.Fits cap) := by
  unfold Pattern.Fits
  infer_instance

theorem monotone {a b : Nat} (le : a ≤ b) : space a ≤ space b := by
  have h := Nat.succ_le_succ le
  exact Nat.mul_le_mul h (Nat.mul_le_mul h (Nat.mul_le_mul_right _ h))

theorem fits56 {cap : Nat} {s : Pattern} (small : cap ≤ 131071) (fits : s.Fits cap) :
    code cap s < 2^56 :=
  Nat.lt_of_lt_of_le (exact_code fits).1 (show space cap ≤ space 131071 from monotone small)

def write (cap : Nat) (s : Pattern) := Wire.little 7 (code cap s)

def read (cap : Nat) (v : Bytes) : Option Pattern :=
  if v.length = 7 then
    let s := recover cap (Wire.value (Wire.unpack v))
    if s.Valid ∧ s.Fits cap ∧ write cap s = v then some s else none
  else none

theorem accepts {cap : Nat} {s : Pattern} {v : Bytes} (small : cap ≤ 131071) :
    read cap v = some s ↔ s.Valid ∧ s.Fits cap ∧ write cap s = v := by
  constructor
  · intro eq
    unfold read at eq
    split at eq
    next =>
      dsimp only at eq
      split at eq
      next ok => cases eq;exact ok
      next => contradiction
    next => contradiction
  · rintro ⟨valid,fits,rfl⟩
    have eq : Wire.value (Wire.unpack (write cap s)) = code cap s := by
      rw [write,Wire.unpack_little,Wire.value_low (fits56 small fits)]
    have size : (write cap s).length = 7 := Wire.little_length ..
    simp only [read,size,eq,(exact_code fits).2,valid,fits,true_and,ite_true]

theorem roundtrip7 {cap : Nat} {ts : List Token} {h out : Bytes}
    (small : cap ≤ 131071) (ok : Expands Group.limits h ts out)
    (fit : Wave.Rebase.required ts ≤ cap) :
    let v := write cap (Pattern.scan ts)
    v.length = 7 ∧ (read cap v).map Pattern.book = some (pending ts) := by
  have ⟨valid,exact⟩ := Pattern.exact ts
  have result := (accepts small).mpr ⟨valid,Pattern.within ok fit,rfl⟩
  exact ⟨Wire.little_length ..,by rw [result,Option.map_some,exact]⟩

end RCompress.Zstd.Backward.Deferred
