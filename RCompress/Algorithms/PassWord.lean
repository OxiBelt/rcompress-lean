import RCompress.Algorithms.PassJump

namespace RCompress.Deflate.Screen.Residual.Rows

def word (r : Row) :=
  (next r .low).val + 128*(next r .high).val + 16384*(next r .matchCode).val +
    2097152*weightAt r

def bank : Vector UInt32 count := Vector.ofFn fun r => UInt32.ofNat (word r)

def field (w : Nat) : Kind → Nat
  | .low => w%128
  | .high => w/128%128
  | .matchCode => w/16384%128

theorem bounds (r : Row) :
    (next r .low).val < 116 ∧ (next r .high).val < 116 ∧
    (next r .matchCode).val < 116 ∧ weightAt r ≤ 8 :=
  ⟨(next r _).isLt,(next r _).isLt,(next r _).isLt,capped _⟩

theorem used (r : Row) : word r < 2^25 := by have := bounds r;unfold word;omega

theorem access (r : Row) : bank[r.val].toNat = word r := by
  have bound := used r
  rw [bank,Vector.getElem_ofFn,UInt32.toNat_ofNat',Nat.mod_eq_of_lt (by
    change word r < 2^32;omega)]

theorem field_eq (r : Row) (k : Kind) : field bank[r.val].toNat k = (next r k).val := by
  have room := bounds r
  rw [access]
  unfold word
  cases k <;> rw [field] <;> omega

def use (r : Row) (k : Kind) : Row :=
  ⟨field bank[r.val].toNat k,by rw [field_eq];exact (next r _).isLt⟩

def output (r : Row) := bank[r.val].toNat/2097152

theorem use_eq : use = next := by
  funext r k
  exact Fin.ext (field_eq r k)

theorem output_eq (r : Row) : output r = weightAt r := by
  have room := bounds r
  rw [output,access,word];omega

theorem sizeBits :
    (count*25+7)/8 = 363 ∧ count*4 = 464 ∧ count*4*21 < 10071 := by decide

end RCompress.Deflate.Screen.Residual.Rows
