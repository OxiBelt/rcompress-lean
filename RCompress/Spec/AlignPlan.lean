import RCompress.Algorithms.AlignSlide

namespace RCompress.Deflate.Splice.Align
open Wire

structure Chunk where
  data : List Piece
  weight : Nat
  deriving Repr, BEq

def work (x : Chunk) (p : Nat) := if p%8 = 0 then 0 else x.weight

structure Bill where
  finish : Nat
  shifts : Nat
  inserted : Nat
  deriving Repr, BEq, DecidableEq

def Bill.pay (v : Bill) (price count : Nat) : Bill :=
  ⟨v.finish,price+v.shifts,count+v.inserted⟩

def Bill.noWorse (u v : Bill) :=
  u.finish ≤ v.finish ∧ u.shifts ≤ v.shifts ∧ u.inserted ≤ v.inserted

abbrev Permit := Bool → Nat → List Piece → Prop

def free (_ : Bool) (_ : Nat) (_ : List Piece) := True
def compact (last : Bool) (p : Nat) (xs : List Piece) :=
  if last then xs = [] else ∃ a ∈ menu p, xs = pieces p a

/-- A separate filler may precede each independent chunk. Allow
    arbitrary trailing empty blocks in the specification. -/
inductive Plan (r : Dynamic.Rule) (mode : Permit) :
    Nat → List Chunk → List Piece → Bill → Prop
  | finish {p filler} : Parts r filler [] → mode true p filler →
    Plan r mode p [] filler ⟨endAt p filler,0,filler.length⟩
  | step {p filler x xs suffix v} : Parts r filler [] → mode false p filler →
    Plan r mode (endAt (endAt p filler) x.data) xs suffix v →
    Plan r mode p (x::xs) (filler++x.data++suffix) (v.pay (work x (endAt p filler)) filler.length)

variable {r : Dynamic.Rule} {mode : Permit} {p q b : Nat} {xs : List Chunk}
    {out : List Piece} {v : Bill}

theorem Plan.loosen (ok : Plan r mode p xs out v) : Plan r free p xs out v := by
  induction ok with
  | finish valid => exact .finish valid trivial
  | step valid _ _ ih => exact .step valid trivial ih

theorem Plan.ending (ok : Plan r mode p xs out v) : endAt p out = v.finish := by
  induction ok with
  | finish => rfl
  | step _ _ _ ih =>
    rw [append,append];exact ih

theorem slide (ok : Plan r free q xs out v) (budget : Reach p q b) :
    ∃ ys w, Plan r compact p xs ys w ∧ w.finish ≤ v.finish ∧
      w.shifts ≤ v.shifts ∧ w.inserted ≤ v.inserted+b := by
  induction ok generalizing p b with
  | @finish pos filler pad _ =>
    exact ⟨[],_,.finish .nil rfl,
      Nat.le_trans budget.1 (move pos filler),Nat.le_refl _,Nat.zero_le _⟩
  | @step q filler x xs tail cost pad _ prior ih =>
    have credit := budget.chain (allowed pad rfl q)
    obtain ⟨a,checked,held,safe,aligns⟩ := choose credit
    obtain ⟨blocks,bill,plan,le,small,freeSlots⟩ := ih (safe.after x.data)
    refine ⟨_,_,.step (legitimate _ _ _) ⟨a,checked,rfl⟩ plan,le,?_,?_⟩
    · apply Nat.add_le_add _ small
      unfold work;split <;> split <;> first | omega | grind
    · simp only [Bill.pay];omega

end RCompress.Deflate.Splice.Align
