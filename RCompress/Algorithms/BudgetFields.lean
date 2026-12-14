import RCompress.Algorithms.BudgetRecord

namespace RCompress.Brotli.Retention
open Resize

def Budget.number (p : Budget) :=
  ((p.fixed.toNat*2^63+p.words.code)*2^62+p.window)*2^62+p.retained

def Budget.pack (p : Budget) := BitVec.ofNat 188 p.number

def unpack (x : BitVec 188) : Budget :=
  let v := x.toNat
  ⟨v/2^62%2^62,v%2^62,decide (1 = v/2^187),Words.unpack (v/2^124%2^63)⟩

theorem exact_pack (p : Budget) (left : p.window < 2^62) (right : p.retained < 2^62)
    (small : p.words.code < 2^63) : unpack p.pack = p := by
  have flag : p.fixed.toNat ≤ 1 := by cases p.fixed <;> decide
  have value : p.pack.toNat = p.number := by
    rw [Budget.pack,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    unfold Budget.number;omega
  rw [unpack,value]
  have a : p.number / 2^62 % 2^62 = p.window := by unfold Budget.number;omega
  have b : p.number % 2^62 = p.retained := by unfold Budget.number;omega
  have c : p.number / 2^187 = p.fixed.toNat := by unfold Budget.number;omega
  have z : p.number / 2^124 % 2^63 = p.words.code := by unfold Budget.number;omega
  simp only [a,b,c,z,Words.decode]
  cases p with | mk window retained fixed words => cases fixed <;> rfl

theorem recover {a d : Nat} (wa : a ≤ 2^62-16) (wd : d ≤ 2^62-16)
    (ss : List Site) : unpack (accumulate a d ss).pack = summary a d ss := by
  obtain ⟨left,right,small⟩ := fields wa wd ss
  rw [accumulate_eq,exact_pack _ left right small]

end RCompress.Brotli.Retention
