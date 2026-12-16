import RCompress.Formats.Deflate.Coupled.GapPrice
import RCompress.Formats.Deflate.Coupled.ByteOptimum

import RCompress.Formats.Deflate.PackedColumns

namespace RCompress.Deflate.Coupled.Pairs
open RCompress.Deflate.Dynamic Wire PrefixCode

def PairBest (x : UInt8) (n : Nat) :=
  (∃ b v, Single x b v n ∧ usedBits b x = 2) ∧
  ∀ b v m, Single x b v m → usedBits b x = 2 → n ≤ m

theorem attains (x : UInt8) : PairBest x (cost x.toNat) := by
  refine ⟨⟨_,_,(wire x).1,(paid x).2.1⟩,?_⟩
  intro b v m h equal
  obtain ⟨on,rfl,_⟩ := unique h
  exact restrictPrice on equal

theorem best_iff (x : UInt8) (n : Nat) : PairBest x n ↔ n = cost x.toNat := by
  constructor
  · intro yes
    obtain ⟨a,v,chosen,eq⟩ := yes.1
    obtain ⟨b,w,minimal,body⟩ := (attains x).1
    exact Nat.le_antisymm (yes.2 _ _ _ minimal body) ((attains x).2 a v n chosen eq)
  · rintro rfl
    exact attains x

def Forced (i : Nat) := Band.Region i ∧ 1 < slack i
instance (i : Nat) : Decidable (Forced i) := by unfold Forced;infer_instance

theorem separation (x : UInt8) :
    Forced x.toNat ↔ ∀ b v m, Single x b v m → usedBits b x = 2 →
      Band.optimum x < v.length := by
  constructor
  · rintro ⟨reg,d⟩ b v m valid body
    have len := (unique valid).2.2
    have min := (attains x).2 _ _ _ valid body
    have bad := mt (positions x.toNat).mp (show ¬ slack x.toNat ≤ 1 by omega)
    rw [Band.optimum,ite_eq_left reg]
    omega
  · intro all
    obtain ⟨b,v,valid,body⟩ := (attains x).1
    have more := all _ _ _ valid body
    have len := (unique valid).2.2
    have high := maxCost x.toNat
    rw [Band.optimum] at more
    split at more
    next yes =>
      exact ⟨yes,by have := positions x.toNat;omega⟩
    next => omega

theorem countOk (x : UInt8) : CountsOK (books x) := by
  have n : (books x).literals.length = 257 := vector_size x.toNat_lt (Nat.le_refl _)
  have d : (books x).distances.length = 1 := rfl
  unfold CountsOK
  omega

open RCompress.Deflate.Describe.Number.Cache

theorem noBetter (x : UInt8) {other : Bits} (h : HeaderSpec .complete (books x) other) :
    (model x).fields.length ≤ other.length := by
  let b : Learned.Model :=
    ⟨books x,other,h⟩
  obtain ⟨on,prices,quote⟩ := paid x
  have p : usedBits b x = 2 := prices
  have low := restrictPrice (b := b) (x := x) on p
  rw [charged,p] at low
  rw [charged,prices] at quote
  change (model x).fields.length ≤ b.fields.length
  omega

attribute [local irreducible] Packed.bits

theorem oracle (x : UInt8) :
    (Packed.bits (books x)).length = (model x).fields.length := by
  have ok : Legal .complete (books x).literals (books x).distances :=
    (complete x.toNat x.toNat_lt).2
  have small := Packed.optimal (countOk x) ok (header x)
  refine Nat.le_antisymm small ?_
  exact noBetter x (Packed.coder.ok _ (countOk x) ok)

end RCompress.Deflate.Coupled.Pairs
