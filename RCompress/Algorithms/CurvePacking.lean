import RCompress.Core.CurveOrder
import RCompress.Algorithms.CurveVector

namespace RCompress.Deflate.Describe.Number.Cache
open Stair.Bands

def Series.localCode (u : Series) :=
  Stair.rank u.tail + stride u.slope * (u.start-8*u.slope)

def Series.index (u : Series) := offset u.slope + u.localCode

def unpackSeries (v : Nat) : Series :=
  let t := Stair.Bands.select v 26
  let k := v-offset t
  ⟨8*t+k/stride t,t,Stair.decode t 5 (k%stride t)⟩

variable {u : Series}

theorem Series.low (ok : u.Fits) : Stair.rank u.tail < stride u.slope := by
  have le := Stair.range ok.2.2.2.2
  rw [ok.2.2.2.1] at le
  exact le

theorem Series.upper (ok : u.Fits) : u.localCode < Stair.Bands.size u.slope := by
  have rank := Series.low ok
  have pos : 0 < stride u.slope := Stair.positive _ _
  have high : u.start - 8*u.slope < starts u.slope := by
    obtain ⟨_,x,y,_⟩ := ok
    unfold starts;omega
  rw [localCode,Stair.Bands.size,← Nat.div_lt_iff_lt_mul pos,Nat.add_mul_div_left _ _ pos,
    Nat.div_eq_of_lt rank,Nat.zero_add]
  exact high

theorem Series.zone (ok : u.Fits) :
    offset u.slope ≤ u.index ∧ u.index < offset (u.slope+1) := by
  rw [index,offset.eq_2]
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (upper ok) _⟩

theorem Series.bound (ok : u.Fits) : u.index < offset 27 :=
  Nat.lt_of_lt_of_le (zone ok).2 (Stair.Bands.mono (Nat.succ_le_succ ok.1))

theorem Series.back (ok : u.Fits) : unpackSeries u.index = u := by
  have zone := Series.zone ok
  have rank := Series.low ok
  have pos : 0 < stride u.slope := Stair.positive _ _
  have tail := Stair.roundtrip ok.2.2.2.2
  rw [ok.2.2.2.1] at tail
  simp only [unpackSeries,Stair.Bands.choose ok.1 zone.1 zone.2]
  simp only [index,Nat.add_sub_cancel_left,
    localCode,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt rank,Nat.zero_add,
    Nat.add_sub_of_le ok.2.1,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt rank,tail]

end RCompress.Deflate.Describe.Number.Cache
