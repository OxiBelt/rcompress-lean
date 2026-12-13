import RCompress.Cost.IndependentChoices
import RCompress.Cost.ZstdGuarantee
import RCompress.Cost.ZstdSizing

/-! Sequence boundaries and the exact variable bit cost. A partially
    explored path may have earlier literals already included in the count
    of its first sequence. They are charged here at raw rate. -/
namespace RCompress.Zstd.BitPath
open LZ RCompress.Zstd.Quotient RCompress.Zstd.Seq

def key (pending : Nat) (ts : List Token) : Label :=
  let t := tally (Group.groups pending ts)
  ⟨t.state, 8*(pending+(Group.pool ts).length) + (if t.count = 0 then 0 else 17) + t.bits⟩

def score (ts : List Token) := (key 0 ts).bits

def Used (pending : Nat) (ts : List Token) := Group.groups pending ts ≠ []

def Admits (limit pending : Nat) (ts : List Token) :=
  ∀ q ∈ Group.groups pending ts, q.literals ≤ limit

def terminal (n : Nat) : Label := ⟨project zero,8*n⟩

def finalFee (q : Sequence) (n : Nat) : Label :=
  ⟨(applySymbols (codes q) (project zero)).1,8*q.literals + extra q + 17 + 8*n⟩

variable {ts : List Token} {a : Bytes} {b : UInt8}
  {p l d n : Nat}

theorem key_literal (p : Nat) (b : UInt8) (ts : List Token) :
    key p (.lit b :: ts) = key (p+1) ts := by
  simp [key,Group.groups,Group.pool,Nat.add_assoc,Nat.add_comm]
  rfl

theorem admit_literal :
    Admits l p (.lit b :: ts) ↔ Admits l (p+1) ts := Iff.rfl

theorem admit_match :
    Admits l p (.copy d n :: ts) ↔ p ≤ l ∧ Admits l 0 ts := by
  rw [Admits,Group.groups,List.forall_mem_cons];rfl

theorem key_match (used : Used 0 ts) (d n p : Nat) :
    key p (.copy d n :: ts) = (key 0 ts).push ⟨p,d+3,n⟩ := by
  let q : Sequence := ⟨p,d+3,n⟩
  let next := Group.groups 0 ts
  have change : tally (Group.groups p (.copy d n :: ts)) = prepend q (tally next) := rfl
  have ne : (tally next).count ≠ 0 := by rw [count_eq];exact Nat.ne_of_gt (List.length_pos_iff.mpr used)
  have pool : Group.pool (.copy d n :: ts) = Group.pool ts := by simp [Group.pool]
  unfold next at change ne
  simp [key,change,prepend,ne,Label.push,pool,q]
  omega

theorem no_matches (a : Bytes) (p : Nat) : Group.groups p (a.map Token.lit) = [] := by
  induction a generalizing p with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,Group.groups,ih]

theorem just_literals (a : Bytes) : Group.pool (a.map Token.lit) = a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    unfold Group.pool at *
    simp [ih]

theorem key_terminal (a : Bytes) (p : Nat) :
    key p (a.map Token.lit) = terminal (p+a.length) := by
  simp [key,terminal,no_matches,just_literals,tally,blank]

theorem key_last (a : Bytes) (d n p : Nat) :
    key p (.copy d n :: a.map Token.lit) = finalFee ⟨p,d+3,n⟩ a.length := by
  have pool : Group.pool (.copy d n :: a.map Token.lit) = a := by
    rw [show Group.pool (.copy d n :: a.map Token.lit) = Group.pool (a.map Token.lit) by
      simp [Group.pool],just_literals]
  simp [key,Group.groups,pool,no_matches,tally,blank,prepend,finalFee]
  omega

end RCompress.Zstd.BitPath
