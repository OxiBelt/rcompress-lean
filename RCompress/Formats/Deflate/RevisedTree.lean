import RCompress.Formats.Deflate.TreeUpdate
namespace RCompress.Deflate.Variant.Donor
open PrefixCode RCompress.Deflate.Dynamic

structure Choice where
  symbol : Nat
  split : Bool
  deriving Repr, BEq, DecidableEq

def donor (b : Books) (x : Choice) := width b.literals x.symbol
def allotted (b : Books) (x : Choice) := donor b x+x.split.toNat
def remaining (b : Books) (x : Choice) := if x.split then allotted b x else 0

def Can (b : Books) (x : Choice) :=
  x.symbol < 285 ∧ 0 < donor b x ∧ allotted b x ≤ 15 ∧
    (x.symbol = 256 → x.split = true)

instance (b : Books) (x : Choice) : Decidable (Can b x) := by unfold Can;infer_instance

def updated (b : Books) (x : Choice) :=
  Edit.assign (source b) x.symbol (remaining b x) (allotted b x)

variable {b : Books} {x : Choice}

theorem mass (ok : Can b x) :
    scaledUnit 15 (remaining b x)+scaledUnit 15 (allotted b x) =
      scaledUnit 15 (width (source b) x.symbol) := by
  rw [at_old b ok.1]
  obtain ⟨_,pos,le,_⟩ := ok
  rw [remaining,allotted]
  cases h : x.split with
  | false => simp [donor,scaledUnit];rfl
  | true =>
    simp [allotted,h] at le
    exact Edit.halves pos (by omega)

theorem full (base : Base b) (ok : Can b x) : used (updated b x) 15 = 2^15 := by
  have le : remaining b x ≤ 15 := by rw [remaining];split;exact ok.2.2.1;omega
  rw [updated,Edit.preserve_mass (by rw [size base];exact ok.1)
    (small b) le ok.2.2.1 (mass ok),budget base]

theorem fits (base : Base b) (ok : Can b x) : Fits (updated b x) 15 := by
  have le : remaining b x ≤ 15 := by rw [remaining];split;exact ok.2.2.1;omega
  exact ⟨Nat.le_of_eq (full base ok),Edit.assign_small (small b) le ok.2.2.1 _⟩

def revise (base : Base b) (ok : Can b x) : Books :=
  ⟨updated b x,b.distances,fits base ok,b.right⟩

theorem widths (base : Base b) (ok : Can b x) {j : Nat} (inside : j < 285) :
    width (revise base ok).literals j =
      if j = x.symbol then remaining b x else width b.literals j := by
  change width (updated b x) j = _
  rw [updated,Edit.assigned (by rw [size base];exact ok.1)
    (by rw [size base];exact inside),at_old b inside]

theorem target (base : Base b) (ok : Can b x) :
    ordinary (revise base ok) = allotted b x := by
  change width (updated b x) 285 = _
  rw [updated,← size base,Edit.last_assigned]

theorem valid (base : Base b) (ok : Can b x) :
    CountsOK (revise base ok) ∧
      Legal .complete (revise base ok).literals (revise base ok).distances := by
  have len : (revise base ok).literals.length = 286 := by
    simp [revise,updated,Edit.assign,size base]
  refine ⟨⟨by omega,by omega,base.1.2.2⟩,?_,Or.inr (Or.inl (full base ok)),base.2.1.2.2⟩
  rw [widths base ok (by decide : 256 < 285)]
  split
  next e =>
    rw [remaining,ite_eq_left (ok.2.2.2 e.symm),allotted]
    have := ok.2.1
    omega
  next => exact base.2.1.1

theorem writable (base : Base b) (ok : Can b x) :
    ∃ bits, write .complete (revise base ok) menu = some bits ∧
      HeaderSpec .complete (revise base ok) bits :=
  write_exists (valid base ok).1 (valid base ok).2

end RCompress.Deflate.Variant.Donor
