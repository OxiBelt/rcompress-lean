import RCompress.Cost.PairOrByte

namespace RCompress.Zstd.FSE.Fields
open Wire

inductive Mix : FieldCursor → Nat → Nat → Prop
  | endInput {c : FieldCursor} : c.read 2 = none → Mix c 1 0
  | terminal {c d : FieldCursor} {x : Nat} :
      c.read 2 = some (x,d) → x < 3 → Mix c 1 0
  | pair {c d : FieldCursor} {p b : Nat} :
      c.read 2 = some (3,d) → Mix d p b → Mix c (p+1) b
  | byte {c d : FieldCursor} {p b : Nat} :
      burst c = some d → Mix d p b → Mix c p (b+1)

variable {c : FieldCursor} {p b : Nat}

theorem Mix.shape (ok : Mix c p b) :
    b ≤ potential c ∧ p+4*b = visits c := by
  induction ok with
  | endInput hit => rw [visits,hit];exact ⟨Nat.zero_le _,rfl⟩
  | terminal hit lt => rw [visits,hit];simp [lt]
  | pair hit _ ih => rw [firstPair hit];have := shrinks hit;omega
  | byte hit _ ih => rw [paid hit,adds 4 (covers hit).1];omega

theorem pairs (c : FieldCursor) : Mix c (visits c) 0 := by
  rw [visits];split
  next none => exact .endInput none
  next x r field =>
    split
    next small => exact .terminal field small
    next high =>
      have := (FieldCursor.form field).1
      have eq : x = 3 := by omega
      subst x
      exact .pair field (pairs r)
termination_by c.stream.length
decreasing_by apply less;assumption

theorem feasible : Mix c p b ↔ b ≤ potential c ∧ p+4*b = visits c := by
  refine ⟨Mix.shape,fun h => ?_⟩
  induction b generalizing c with
  | zero => rw [show p = visits c by omega];exact pairs _
  | succ b ih =>
    obtain ⟨d,hit⟩ := existsBurst (show 0 < potential c by omega)
    rw [paid hit,adds 4 (covers hit).1] at h
    exact .byte hit (ih (by omega))

structure Rates where
  start : Nat
  pair : Nat
  byte : Nat
  deriving Repr,BEq

def Rates.price (r : Rates) (p b : Nat) :=
  p*r.pair + b*r.byte + if b = 0 then 0 else r.start

theorem full (c : FieldCursor) : Mix c (count c).single (count c).full := by
  apply feasible.mpr
  have eq := saving c
  dsimp only [Tally.iterations] at eq
  have := (counted c).1
  omega

/-- For constant pair and byte prices and a setup cost paid only
    when bytes are actually used, only two schedules can be needed. -/
theorem corners (r : Rates) (ok : Mix c p b) :
    min (r.price (visits c) 0) (r.price (count c).single (count c).full) ≤ r.price p b := by
  obtain ⟨bound,bill⟩ := ok.shape
  obtain ⟨_,endAt⟩ := (full c).shape
  have capacity := (counted c).1
  by_cases high : 4*r.pair ≤ r.byte
  · apply Nat.le_trans (Nat.min_le_left ..)
    have step := Nat.mul_le_mul_left b high
    simp only [Rates.price,← bill,Nat.add_mul,Nat.mul_comm 4 b,Nat.mul_assoc,
      Nat.zero_mul,↓reduceIte]
    omega
  by_cases empty : b = 0
  · subst b;rw [← bill];simp only [Nat.mul_zero,Nat.add_zero];exact Nat.min_le_left ..
  apply Nat.le_trans (Nat.min_le_right ..)
  have top : (count c).full ≠ 0 := by omega
  have diff := Nat.mul_le_mul_left ((count c).full-b) (Nat.le_of_not_ge high)
  have size : p = (count c).single + ((count c).full-b)*4 := by omega
  simp only [Rates.price,empty,top,↓reduceIte,size,Nat.add_mul]
  rw [Nat.mul_assoc,Nat.add_assoc]
  have split : (count c).full = (count c).full-b+b := by omega
  have eq := congrArg (· * r.byte) split
  rw [Nat.add_mul] at eq
  omega

end RCompress.Zstd.FSE.Fields
