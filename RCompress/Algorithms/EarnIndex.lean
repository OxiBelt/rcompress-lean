import RCompress.Algorithms.EarnCode
import RCompress.Algorithms.PatchRun

namespace RCompress.Deflate.Splice.EditBudget
open Wire

theorem dropped (bs : Bits) (k : Nat) : value (bs.drop k) = value bs / 2^k := by
  induction k generalizing bs with
  | zero => simp
  | succ k ih =>
    cases bs with
    | nil => simp [value]
    | cons b bs =>
      rw [List.drop_succ_cons,ih,Nat.pow_succ,Nat.mul_comm (2^k),← Nat.div_div_eq_div_mul]
      have le : b.toNat < 2 := by cases b <;> decide
      rw [value,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt le,Nat.zero_add]

def highBits (a : Array UInt8) (p : Nat) :=
  if p%8 = 0 then 0 else (a[p/8]?.getD 0).toNat / 2^(p%8)

theorem extract (a : Array UInt8) (p : Nat) :
    highBits a p = value (Patch.hint a p) := by
  rw [highBits,Patch.hint,Patch.view]
  split
  next => simp [value]
  next => rw [dropped,octet_value]

def inspect (a : Array UInt8) (mark : Patch.Mark) (cap : Nat) :=
  entry mark.bits cap (highBits a mark.bits)

theorem inspect_eq {orig : Bytes} {xs : List Piece} {h : Bits}
    (ok : Patch.Located orig xs h) {cap : Nat} (pos : 0 < cap) :
    let report := inspect orig.toArray (Patch.scan 0 xs) cap
    let p := Align.endAt 0 xs
    report < 8 ∧ debit report = needed p cap h ∧ saved report = gain p cap h := by
  simp only [inspect,Patch.scan_eq,extract,(Patch.parts ok).2]
  exact ⟨Nat.mod_lt _ (by decide), (lookup pos ok.padding).2⟩

theorem bucket {orig : Bytes} {xs : List Piece} {h : Bits}
    (ok : Patch.Located orig xs h) {cap : Nat} (pos : 0 < cap) :
    saved (inspect orig.toArray (Patch.scan 0 xs) cap) ∈ spectrum := by
  rw [(inspect_eq ok pos).2.2]
  exact range pos ok.padding

end RCompress.Deflate.Splice.EditBudget
