import RCompress.Formats.Zstd.Joint.BitTariff
import RCompress.Formats.Zstd.Joint.HeaderDistinction

namespace RCompress.Zstd.Joined.Stored
open LZ LZ.Wave LZ.Wave.Joint

structure State where
  late : Late
  lits : Nat
  seqs : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

def state (ts : List Token) : State :=
  ⟨(account ts).1,bucket (Group.pool ts).length,sequenceStair.key (count ts)⟩

def next (u : Bool) (t : Token) (s : State) : State × Nat :=
  let p := move s.late t
  match t with
  | .lit _ => (⟨p.1,bucket (s.lits+1),s.seqs⟩,p.2+8*payload u 1)
  | .copy .. => (⟨p.1,s.lits,sequenceStair.key (s.seqs+1)⟩,p.2)

def endCost (u : Bool) (s : State) :=
  (s.late.resolve 0).2 + 8*header u s.lits + overhead s.seqs

def base (u : Bool) : Machine State where
  empty := ⟨.raw,0,0⟩
  next := next u
  close := endCost u

def amount (u : Bool) (ts : List Token) :=
  (finish 0 ts).bits + 8*literalPrice u (Group.pool ts).length + overhead (count ts)

def collected (u : Bool) (ts : List Token) :=
  (account ts).2 + 8*payload u (Group.pool ts).length

theorem update (u : Bool) (t : Token) (ts : List Token) :
    (next u t (state ts)).1 = state (t::ts) ∧
      (next u t (state ts)).2 + collected u ts = collected u (t::ts) := by
  cases t with
  | lit b =>
    have size : (Group.pool (.lit b::ts)).length = (Group.pool ts).length+1 := rfl
    simp only [next,state,size,step,account,count,collected,spill u (Group.pool ts).length,true_and]
    omega
  | copy d n =>
    have size : Group.pool (.copy d n::ts) = Group.pool ts := rfl
    simp only [next,state,size,Stair.advance,account,count,collected,true_and]
    omega

theorem record (u : Bool) (ts : List Token) :
    ((base u).record ts).state = state ts ∧ ((base u).record ts).bits = collected u ts := by
  induction ts with
  | nil => cases u <;> exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    rw [Machine.record]
    simp only [ih.1,ih.2]
    exact update u t ts

theorem priced (u : Bool) (ts : List Token) : (base u).cost ts = amount u ts := by
  have seq : overhead (sequenceStair.key (count ts)) = overhead (count ts) :=
    sequenceStair.plateau _
  rw [Machine.cost,(record u ts).1,(record u ts).2]
  change collected u ts + endCost u (state ts) = amount u ts
  simp only [endCost,state,amount,collected,finish,literalPrice,seq]
  omega

theorem limits (u : Bool) (ts : List Token) :
    ((base u).record ts).state.lits ≤ 4096 ∧ ((base u).record ts).state.seqs ≤ 32512 := by
  rw [(record u ts).1]
  exact ⟨cap _,Nat.min_le_left ..⟩

end RCompress.Zstd.Joined.Stored
