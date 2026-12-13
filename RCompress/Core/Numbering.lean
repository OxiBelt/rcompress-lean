import Init

namespace RCompress

/-- Exact enumeration by dense consecutive natural numbers. -/
structure Numbering (α : Type) where
  count : Nat
  positive : 0 < count
  rank : α → Nat
  unrank : Nat → α
  bound : ∀ x, rank x < count
  decode : ∀ x, unrank (rank x) = x
  encode : ∀ i, i < count → rank (unrank i) = i

namespace Numbering
variable {α β : Type}

def transform (p : Numbering α) (f : α → β) (g : β → α)
    (fg : ∀ x, f (g x) = x) (gf : ∀ x, g (f x) = x) : Numbering β where
  count := p.count
  positive := p.positive
  rank x := p.rank (g x)
  unrank i := f (p.unrank i)
  bound x := p.bound (g x)
  decode x := by rw [p.decode,fg]
  encode i lt := by rw [gf,p.encode i lt]

def choice (p : Numbering α) (q : Numbering β) : Numbering (α ⊕ β) where
  count := p.count + q.count
  positive := Nat.add_pos_left p.positive _
  rank
    | .inl x => p.rank x
    | .inr y => p.count + q.rank y
  unrank i := if i < p.count then .inl (p.unrank i) else .inr (q.unrank (i-p.count))
  bound := by
    rintro (x|x)
    · exact Nat.lt_of_lt_of_le (p.bound _) (Nat.le_add_right ..)
    · exact Nat.add_lt_add_left (q.bound _) _
  decode := by
    rintro (x|x)
    · simp [p.bound,p.decode]
    · simp [q.decode]
  encode i lt := by
    by_cases l : i < p.count
    · rw [ite_eq_left l];exact p.encode i l
    rw [ite_eq_right l];dsimp only
    rw [q.encode (i-p.count) (by omega)];omega

def pair (p : Numbering α) (q : Numbering β) : Numbering (α × β) where
  count := q.count*p.count
  positive := Nat.mul_pos q.positive p.positive
  rank v := p.rank v.1 + p.count*q.rank v.2
  unrank i := (p.unrank (i%p.count),q.unrank (i/p.count))
  bound := by
    intro v
    apply (Nat.div_lt_iff_lt_mul p.positive).mp
    rw [Nat.add_mul_div_left _ _ p.positive,Nat.div_eq_of_lt (p.bound _),Nat.zero_add]
    exact q.bound _
  decode := by
    intro v
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (p.bound _),p.decode,
      Nat.add_mul_div_left _ _ p.positive,Nat.div_eq_of_lt (p.bound _),Nat.zero_add,q.decode]
  encode i lt := by
    dsimp only
    rw [p.encode _ (Nat.mod_lt _ p.positive),q.encode _ ((Nat.div_lt_iff_lt_mul p.positive).mpr lt)]
    exact Nat.mod_add_div ..

def optional (p : Numbering α) : Numbering (Option α) where
  count := p.count+1
  positive := Nat.succ_pos _
  rank
    | none => 0
    | some x => p.rank x + 1
  unrank
    | 0 => none
    | i+1 => some (p.unrank i)
  bound := by
    rintro (_|x)
    · exact Nat.succ_pos _
    · exact Nat.succ_lt_succ (p.bound _)
  decode := by rintro (_|x) <;> simp [p.decode]
  encode i lt := by
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (p.encode i (Nat.lt_of_succ_lt_succ lt))

def numbers (n : Nat) (ok : 0 < n) : Numbering (Fin n) where
  count := n
  positive := ok
  rank x := x.val
  unrank i := ⟨i%n,Nat.mod_lt _ ok⟩
  bound x := x.isLt
  decode x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  encode _ lt := Nat.mod_eq_of_lt lt

def byte : Numbering UInt8 where
  count := 256
  positive := by decide
  rank := UInt8.toNat
  unrank := UInt8.ofNat
  bound x := x.toNat_lt
  decode _ := UInt8.ofNat_toNat
  encode i lt := by rw [UInt8.toNat_ofNat',Nat.mod_eq_of_lt lt]

def word (n : Nat) : Numbering (BitVec n) where
  count := 2^n
  positive := Nat.pow_pos (by decide)
  rank x := x.toNat
  unrank i := BitVec.ofNat n i
  bound x := x.isLt
  decode x := by simp
  encode i lt := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]

theorem minimum (p : Numbering α) (f : α → Nat) (injective : ∀ a b, f a = f b → a = b)
    (capacity : Nat) (small : ∀ a, f a < capacity) : p.count ≤ capacity := by
  let xs := (List.range p.count).map fun i => f (p.unrank i)
  have unique : xs.Nodup := by
    rw [List.Nodup,List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem ?_
    intro i j hi hj lt eq
    have h := congrArg p.rank (injective _ _ eq)
    rw [p.encode _ (List.mem_range.mp hi),p.encode _ (List.mem_range.mp hj)] at h
    omega
  have fits : xs ⊆ List.range capacity := by
    intro y mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr (small _)
  simpa [xs] using unique.length_le_of_subset fits

end Numbering
end RCompress
