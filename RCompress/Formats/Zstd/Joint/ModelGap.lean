import RCompress.Formats.Zstd.Joint.FrameSearch

import RCompress.Experiments.HeaderThreshold

namespace RCompress.Zstd.Joined.Stored.Gap
open LZ LZ.Wave RCompress.Zstd.Quotient

variable {v h : Bytes} {ts : List Token}

/-- Realize a fixed valid path in the existing pointwise block-source
    interface. Off the selected input it emits bytes directly. -/
def focus (live : Expands Group.limits [] ts v) : Group.Source where
  tokens xs := if xs = v then ts else xs.map Token.lit
  valid xs := by
    split
    next yes => subst xs;exact live
    next => exact LZ.literals ..

theorem known (live : Expands Group.limits [] ts v) (small : v.length ≤ 131072) :
    (body ts).length ≤ BitPath.score ts/8 + 4 + BitPath.overhead v.length ∧
    ((body ts).length < (selectBlock true v).payload.length →
      BitPath.score ts/8 + 4 ≤ (body ts).length) := by
  have eq : (focus live).tokens v = ts := by simp [focus]
  have prior := BitPath.byte_bounds (focus live) true small
  simpa only [body,List.length_append,Estimate.trial,Group.literals,Group.sequences,eq] using prior

theorem length (live : Expands Group.limits h ts v) (none : count ts = 0) :
    (Group.pool ts).length = v.length := by
  induction live with
  | nil => rfl
  | @cons h t ts a b step _ ih =>
    cases t with
    | lit v =>
      rw [Compact.lit_grows,List.length_append,step.size,ih none]
      simp [Compact.dl,Token.size,Nat.add_comm]
    | copy d n => simp [count] at none

theorem splitPrice (ts : List Token) :
    BitPath.score ts = 8*(Group.pool ts).length + (if count ts = 0 then 0 else 17) +
      (finish 0 ts).bits := by
  simp only [BitPath.score,BitPath.key,Joined.exact,finish,Nat.zero_add]

theorem active (live : Expands Group.limits [] ts v)
    (low : BitPath.score ts/8 + 4 < v.length) :
    0 < count ts ∧ (Group.pool ts).length + 7 ≤ v.length := by
  rw [splitPrice] at low
  by_cases no : count ts = 0
  · have := length live no
    omega
  rw [ite_eq_right no] at low
  omega

theorem variable_fee (live : Expands Group.limits [] ts v) (small : v.length ≤ 131072)
    (pos : 0 < count ts) :
    (body ts).length ≤ BitPath.score ts/8 + 2 +
      literalHeader (Group.pool ts).length + Quotient.amount (count ts) := by
  have h := BitPath.header_bound (Group.pool ts) (Nat.le_refl _)
  rw [← stored live small,measured,literal_eq,Joined.exact,sectionSize,splitPrice]
  simp only [finish,Nat.ne_of_gt pos,ite_false]
  omega

def short : Bytes := [0,1,0,1,0]
def chosen : List Token := [.lit 0,.lit 1,.copy 2 3]

set_option maxHeartbeats 3000000 in
theorem body_only :
    Expands Group.limits [] chosen short ∧
    BitPath.score chosen = 35 ∧ BitPath.score (short.map Token.lit) = 40 ∧
    (body chosen).length = 8 ∧ (body (short.map Token.lit)).length = 7 ∧
    (selectBlock true short).payload.length = 5 := by
  rw [← LZ.decode_iff]
  decide +kernel

end RCompress.Zstd.Joined.Stored.Gap
