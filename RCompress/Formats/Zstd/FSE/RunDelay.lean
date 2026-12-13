import RCompress.Formats.Zstd.FSE.RunSweep
import RCompress.Cost.RentThreshold

namespace RCompress.Zstd.FSE.Fields
open Wire Online

/-- Read the first k pairs without testing for an FF byte.
    Stop immediately on the terminator. -/
def delay : Nat → Nat → FieldCursor → Option (Nat × FieldCursor)
  | 0, a, c => skipOnce a c
  | k+1, a, c =>
    match c.read 2 with
    | none => none
    | some (x,d) => if x < 3 then some (a+x,d) else delay k (a+3) d

theorem delay_eq (k a : Nat) (c : FieldCursor) : delay k a c = scalar a c := by
  induction k generalizing a c with
  | zero => rw [delay,skipOnce_eq,skip_eq]
  | succ k ih =>
    rw [delay,scalar]
    cases c.read 2 with
    | none => rfl
    | some pair =>
      obtain ⟨x,d⟩ := pair
      dsimp only;split
      · rfl
      · exact ih _ _

def tally : Nat → FieldCursor → Tally
  | 0,c => count c
  | k+1,c =>
    match c.read 2 with
    | none => ⟨1,0⟩
    | some (x,d) =>
      if x < 3 then ⟨1,0⟩ else
        let next := tally k d
        ⟨next.single+1,next.full⟩

theorem tally_ok (k : Nat) (c : FieldCursor) :
    Mix c (tally k c).single (tally k c).full := by
  induction k generalizing c with
  | zero => exact full _
  | succ k ih =>
    rw [tally];cases hit : c.read 2 with
    | none => exact .endInput hit
    | some pair =>
      obtain ⟨x,d⟩ := pair
      dsimp only;split
      next short => exact .terminal hit short
      next long =>
        have := (FieldCursor.form hit).1
        have eq : x = 3 := by omega
        subst x;exact .pair hit (ih d)

variable {c d : FieldCursor}

theorem delayedThrough (m k : Nat)
    (same : c.stream = List.replicate (2*m) true ++ d.stream) :
    (tally (k+m) c).full = (tally k d).full := by
  induction m generalizing c with
  | zero =>
    have eq := unique (show c.stream = d.stream by simpa using same)
    rw [eq,Nat.add_zero]
  | succ m ih =>
    rw [Nat.mul_succ,Nat.add_comm (2*m),← List.replicate_append_replicate,List.append_assoc] at same
    have read : readLow 2 c.stream = some (3,List.replicate (2*m) true ++ d.stream) :=
      readLow_iff.mpr ⟨by decide,same⟩
    obtain ⟨r,part,rest⟩ := FieldCursor.get read
    rw [Nat.add_succ,tally,part]
    exact ih rest

theorem quota (t : Nat) (c : FieldCursor) :
    (tally (4*t) c).full = potential c-t := by
  induction t generalizing c with
  | zero => exact (counted _).1
  | succ t ih =>
    cases hit : burst c with
    | none =>
      have low := (tally_ok (4*(t+1)) c).shape.1
      rw [unavailable.mp hit] at low ⊢
      rw [Nat.zero_sub];exact Nat.eq_zero_of_le_zero low
    | some d =>
      rw [Nat.mul_succ,delayedThrough 4 _ (covers hit).1,ih,paid hit];omega

theorem formula (t : Nat) (c : FieldCursor) :
    tally (4*t) c = ⟨(count c).single+4*min t (potential c),potential c-t⟩ := by
  have shape := (tally_ok (4*t) c).shape.2
  have all := (full c).shape.2
  rw [(counted c).1] at all
  have q := quota t c
  cases h : tally (4*t) c with
  | mk p b =>
    rw [h] at shape q
    dsimp only at shape q
    congr 1 <;> omega

def adaptive (r : Rates) (a : Nat) (c : FieldCursor) :=
  if r.byte ≥ 4*r.pair then scalar a c
  else if r.start = 0 then skipOnce a c
  else delay (4*threshold r.start (4*r.pair-r.byte)) a c

theorem adaptive_eq (r : Rates) (a : Nat) (c : FieldCursor) :
    adaptive r a c = scalar a c := by
  rw [adaptive];split
  · rfl
  split
  · rw [skipOnce_eq,skip_eq]
  · exact delay_eq ..

end RCompress.Zstd.FSE.Fields
