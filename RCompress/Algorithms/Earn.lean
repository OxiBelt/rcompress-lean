import RCompress.Cost.PadCensus

namespace RCompress.Deflate.Splice.EditBudget
open Wire

/-- The shortest aligned suffix independent of the edit allowance.
    The argument cap is required to be positive by the theorems. -/
def base (p cap : Nat) := (Align.select p cap).getD .direct

def cheap (p cap : Nat) := Align.pieces p (base p cap)

def keep (p cap : Nat) (h : Bits) := Pad.pick p cap h

def needed (p cap : Nat) (h : Bits) := if (keep p cap h).isSome then 1 else 2

def fee (p cap : Nat) :=
  match base p cap with
  | .direct => 0
  | .fixed => 10*Align.ticks p
  | .stored => 35+padding (p+3)

def gain (p cap : Nat) (h : Bits) :=
  match keep p cap h with
  | none => 0
  | some m => (Pad.charge p m - fee p cap)/8

def spectrum := [9,8,7,4,2,1,0]

theorem selected (p : Nat) {cap : Nat} (positive : 0 < cap) :
    Align.select p cap = some (base p cap) := by
  unfold base
  rw [Align.select]
  split
  next => rfl
  next =>
    rw [ite_eq_right (by omega : cap ≠ 0)]
    split <;> rfl

theorem price (p cap : Nat) : (encode p (cheap p cap)).length = fee p cap := by
  unfold fee cheap
  cases b : base p cap with
  | direct => rfl
  | fixed =>
    have := Align.fixedPrice p (Align.ticks p)
    unfold Align.endAt at this
    rw [Align.pieces];exact Nat.add_left_cancel this
  | stored =>
    have := Align.rawPrice p
    unfold Align.endAt at this
    rw [Nat.add_assoc] at this
    rw [Align.pieces];exact Nat.add_left_cancel this

theorem reduce (p cap : Nat) :
    Align.select p cap = Align.select (p%8) (min cap 3) := by
  have three : Align.ticks p ≤ 3 := by unfold Align.ticks padding;omega
  have even : (p%8)%2 = p%2 := by omega
  have zero : cap = 0 ↔ min cap 3 = 0 := by omega
  have ticks : Align.ticks (p%8) = Align.ticks p := by simp [Align.ticks,padding]
  have capEq : Align.ticks p ≤ cap ↔ Align.ticks p ≤ min cap 3 := by omega
  simp only [Align.select,Nat.mod_mod,even,zero,ticks,capEq]

theorem canonical (p cap : Nat) (h : Bits) :
    gain p cap h = gain (p%8) (min cap 3) h := by
  have eq : fee p cap = fee (p%8) (min cap 3) := by
    have tick : Align.ticks p = Align.ticks (p%8) := by simp [Align.ticks,padding]
    have pad : padding (p+3) = padding (p%8+3) := by unfold padding;omega
    simp only [fee,base,reduce p cap,tick,pad]
  simp only [gain,keep,Pad.canonical p cap h,Pad.prices p,eq]

theorem all : (List.range 8).all fun p =>
    [1,2,3].all (fun cap => (Pad.patterns p).all fun h => spectrum.contains (gain p cap h)) :=
  by decide +kernel

theorem range {p cap : Nat} {h : Bits} (positive : 0 < cap) (le : h.length = padding p) :
    gain p cap h ∈ spectrum := by
  have good : min cap 3 ∈ [1,2,3] := by simp;omega
  have len : h.length = padding (p%8) := by simp [le,padding]
  rw [canonical]
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp all _ (List.mem_range.mpr (Nat.mod_lt p (by decide : 0 < 8)))) _
    good) h (Pad.full.mpr len))

end RCompress.Deflate.Splice.EditBudget
