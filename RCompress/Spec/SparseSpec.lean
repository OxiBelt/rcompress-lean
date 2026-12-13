import RCompress.Formats.Zstd.FSE.ZeroPhase
import RCompress.Prefix.Histogram

namespace RCompress.Zstd.FSE.Sparse
open PrefixCode

structure Demand where
  uses : Nat
  required : Bool
  deriving Repr, BEq

/-- The tag 0 leaves a hole, 1..d are positive dyadic counts with
    that transition price, and d+1 gives the negative unit count. -/
def count (d k : Nat) : Int :=
  if k = 0 then 0 else if k = d+1 then -1 else Int.ofNat (2^(d-k))

def distribution (d : Nat) (ks : List Nat) : Distribution := ks.map (count d)
def mass (d : Nat) (ks : List Nat) := ((distribution d ks).map Int.natAbs).sum
def widths (d : Nat) (ks : List Nat) := ks.map (min d)

def fee (d : Nat) (ev : List Demand) (ks : List Nat) :=
  PM.pathCost (ev.map Demand.uses) (widths d ks)

def headBits (d : Nat) (ks : List Nat) :=
  (putCounts (mass d ks) (distribution d ks)).length

def bytes (d : Nat) (ev : List Demand) (ks : List Nat) :=
  (4+headBits d ks+7)/8 + ((2*d+fee d ev ks)/8 + 1)

/-- The declarative search space. Missing trailing indices are implicit.
    A zero count in the middle is subject to the same coverage condition. -/
inductive Admissible (d : Nat) : List Demand → List Nat → Prop where
  | empty : Admissible d [] []
  | implicitEnd {e es} : e.required = false → Admissible d es [] → Admissible d (e::es) []
  | hole {e es ks} : e.required = false → ks ≠ [] → Admissible d es ks →
      Admissible d (e::es) (0::ks)
  | live {e es ks k} : 0 < k → k ≤ d+1 → Admissible d es ks →
      Admissible d (e::es) (k::ks)

def Feasible (d : Nat) (ev : List Demand) (ks : List Nat) :=
  Admissible d ev ks ∧ mass d ks = 2^d

variable {d k : Nat} {ev : List Demand} {ks : List Nat}

theorem tagged (pos : 0 < k) (cap : k ≤ d+1) :
    count d k ≠ 0 ∧ -1 ≤ count d k ∧ (count d k).natAbs = 2^(d-min d k) := by
  rw [count,ite_eq_right (Nat.ne_of_gt pos)]
  split
  next last =>
    rw [last,Nat.min_eq_left (by omega),Nat.sub_self]
    decide
  next small =>
    rw [Nat.min_eq_right (by omega)]
    have high := Nat.two_pow_pos (d-k)
    refine ⟨?_,?_,rfl⟩
    · intro eq
      exact Nat.ne_of_gt high (congrArg Int.natAbs eq)
    · exact Int.le_trans (by decide : (-1 : Int) ≤ 0) (Int.natCast_nonneg _)

theorem mass_cons (d k : Nat) (ks : List Nat) :
    mass d (k::ks) = (count d k).natAbs + mass d ks := rfl

theorem nonempty (ok : Admissible d ev ks) : mass d ks = 0 ↔ ks = [] := by
  induction ok with
  | empty | implicitEnd => simp [mass,distribution]
  | hole _ ne _ ih => simpa [mass_cons,count,ne] using ih
  | @live _ _ ks k pos cap _ _ =>
    rw [mass_cons,(tagged pos cap).2.2]
    have := Nat.two_pow_pos (d-min d k)
    simp

theorem describes (ok : Admissible d ev ks) :
    ks.length ≤ ev.length ∧ FSE.Fits (mass d ks) (distribution d ks) := by
  induction ok with
  | empty => exact ⟨Nat.le_refl _,rfl⟩
  | implicitEnd => exact ⟨Nat.zero_le _,rfl⟩
  | @hole e es ks _ ne prior ih =>
    have left := mt (nonempty prior).mp ne
    have zero : count d 0 = 0 := by simp [count]
    rw [mass_cons,zero,Int.natAbs_zero,Nat.zero_add]
    change _ ∧ FSE.Fits (mass d ks) (count d 0 :: distribution d ks)
    rw [zero,FSE.Fits,Int.natAbs_zero,Nat.sub_zero]
    exact ⟨Nat.succ_le_succ ih.1,by omega,by decide,Nat.zero_le _,ih.2⟩
  | @live e es ks k pos cap _ ih =>
    have t := tagged pos cap
    have big := Nat.two_pow_pos (d-min d k)
    rw [mass_cons]
    change _ ∧ FSE.Fits _ (count d k :: distribution d ks)
    rw [FSE.Fits,Nat.add_sub_cancel_left]
    exact ⟨Nat.succ_le_succ ih.1,by omega,t.2.1,Nat.le_add_right ..,ih.2⟩

end RCompress.Zstd.FSE.Sparse
