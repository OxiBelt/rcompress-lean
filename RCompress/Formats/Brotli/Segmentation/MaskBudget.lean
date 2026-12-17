import RCompress.Formats.Brotli.Segmentation.ReadbackArrays

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

namespace Bank

/-- A trace contains (length, within-row index) for whole-word rewrites.
    Literal and first-only operations never load a mask. -/
abbrev Request := Nat × Nat

def loaded (p : Page) (r : Request) : Bool :=
  decide (4 ≤ r.1 ∧ r.1 ≤ 31) &&
    ((p.masks[r.1-4]?.getD #[])[r.2]?).isSome

def active (w : WordList) (limit : Nat) (r : Request) :=
  decide (4 ≤ r.1 ∧ r.1 ≤ 31 ∧ r.2 < limit ∧ r.2 < population w.depths r.1)

theorem predict (m : Layout) (limit : Nat) (d : Dictionary) :
    loaded (Page.make m limit d) = active d.words limit := by
  funext r
  unfold loaded active
  by_cases h : 4 ≤ r.1 ∧ r.1 ≤ 31
  · rw [Page.retrieve m limit d h.1 h.2]
    apply Bool.eq_iff_iff.mpr
    simp [h.1,h.2,Cached.length,Nat.lt_min]
  · simp [h,show ¬(4 ≤ r.1 ∧ r.1 ≤ 31 ∧ r.2 < limit ∧ r.2 < population d.words.depths r.1)
      from fun q => h ⟨q.1,q.2.1⟩]

structure Bill where
  slots : Nat
  hits : Nat
  misses : Nat
  deriving Repr,DecidableEq,BEq

def measure (p : Page) (qs : List Request) : Bill :=
  ⟨p.slots,(qs.filter (loaded p)).length,(qs.filter (!loaded p ·)).length⟩

def price (w : WordList) (limit : Nat) (qs : List Request) : Bill :=
  let h := (qs.filter (active w limit)).length
  ⟨Page.usage w limit 28,h,qs.length-h⟩

def Bill.work (b : Bill) := b.slots+b.misses

theorem identity (p : Page) (qs : List Request) :
    (measure p qs).hits+(measure p qs).misses = qs.length := by
  simp only [measure]
  induction qs with
  | nil => rfl
  | cons q qs ih => cases h : loaded p q <;> simp [h] <;> omega

theorem priceEq (m : Layout) (limit : Nat) (d : Dictionary) (qs : List Request) :
    measure (Page.make m limit d) qs = price d.words limit qs := by
  have eq := identity (Page.make m limit d) qs
  simp only [measure,Page.cost,predict,price] at eq ⊢
  congr 1
  omega

theorem gains (p : Page) (qs : List Request) :
    (measure p qs).work < qs.length ↔ p.slots < (measure p qs).hits := by
  have e := identity p qs
  simp only [Bill.work,measure] at e ⊢
  omega

theorem trade (p q : Page) (xs : List Request) :
    (measure q xs).work < (measure p xs).work ↔
      (measure p xs).hits+q.slots < (measure q xs).hits+p.slots := by
  have a := identity p xs
  have b := identity q xs
  simp only [measure,Bill.work] at a b ⊢
  omega
end Bank

end Tile

end RCompress.Brotli.Segment
