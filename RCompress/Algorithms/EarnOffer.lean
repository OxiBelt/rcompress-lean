import RCompress.Algorithms.Earn
import RCompress.Cost.PatchPrice

namespace RCompress.Deflate.Splice.EditBudget
open Wire

/-- If the two-edit optimum ties the one-edit optimum, retain
    the latter. -/
def useExtra (g : Nat) (take : Bool) := take && 0 < g

def budget (p cap : Nat) (h : Bits) (take : Bool) :=
  needed p cap h + (useExtra (gain p cap h) take).toNat

def choice (p cap : Nat) (h : Bits) (take : Bool) :=
  Patch.policy p cap (budget p cap h take) h

def minBytes (p cap : Nat) := (p+fee p cap)/8

variable {p cap : Nat} {h : Bits} {m : Pad.Method} {ps : List Piece}

theorem best {xs : List Piece} (live : 0 < cap) :
    Align.endAt p (cheap p cap)%8 = 0 ∧
    (Parts .complete xs [] → xs.length ≤ cap → Align.endAt p xs%8 = 0 →
      fee p cap ≤ (encode p xs).length) := by
  have hit := selected p live
  refine ⟨(Align.member hit).2.2,?_⟩
  intro valid count aligned
  obtain ⟨a,ok,le⟩ := Align.capped valid count aligned
  rw [hit,Option.some.injEq] at ok
  subst a
  rw [← price]
  exact Nat.le_of_add_le_add_left le

theorem increase (live : 0 < cap) (pos : h.length = padding p)
    (hit : keep p cap h = some m) : Pad.charge p m = fee p cap + 8*gain p cap h := by
  have ok := Pad.valid pos hit
  obtain ⟨aligned,allowed⟩ := best (p := p) (xs := Pad.code p h m) live
  have le := allowed ok.valid ok.count ok.aligned
  have other := ok.aligned
  rw [Align.endAt,Pad.size] at other
  rw [Align.endAt,price] at aligned
  rw [Pad.size] at le
  rw [gain,hit]
  dsimp only;omega

theorem options (live : 0 < cap) (p : Nat) (h : Bits) (take : Bool) :
    ∃ ps, choice p cap h take = some ps := by
  cases a : keep p cap h with
  | none =>
    have g : gain p cap h = 0 := by simp [gain,a]
    simp [choice,Patch.policy,budget,needed,a,g,useExtra,selected p live]
  | some m =>
    have h1 : Pad.pick p cap h = some m := a
    by_cases e : useExtra (gain p cap h) take = true
    · simp [choice,Patch.policy,budget,needed,a,e,selected p live]
    · simp [choice,Patch.policy,budget,needed,a,Bool.eq_false_iff.mpr e,h1]


theorem bill (live : 0 < cap) (pos : h.length = padding p)
    {take : Bool} (hit : choice p cap h take = some ps) :
    (encode p ps).length + (if take then 8*gain p cap h else 0) =
      fee p cap + 8*gain p cap h := by
  simp only [choice,Patch.policy,budget,needed] at hit
  cases a : keep p cap h with
  | none =>
    have g : gain p cap h = 0 := by simp [gain,a]
    simp [a,g,useExtra,selected p live] at hit
    cases hit
    rw [g]
    simpa [cheap] using price p cap
  | some m =>
    have h1 : Pad.pick p cap h = some m := a
    have eq := increase live pos a
    cases take
    · simp [a,useExtra,h1] at hit
      cases hit;simp [Pad.size,eq]
    · by_cases good : 0 < gain p cap h
      · simp [a,useExtra,good,selected p live] at hit
        cases hit
        simpa [cheap] using price p cap
      · simp [a,useExtra,good,h1] at hit
        cases hit
        rw [Pad.size];simp [eq,Nat.eq_zero_of_not_pos good]

end RCompress.Deflate.Splice.EditBudget
