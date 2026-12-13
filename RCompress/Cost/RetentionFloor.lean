import RCompress.Algorithms.ScheduledMenus
import RCompress.Algorithms.CutSchedule

namespace RCompress.Zstd.Schedule
open Huffman Literals PrefixCode

/-- Idealized tree, with no description and the most favorable rounding. -/
def idealBits (xs : Bytes) :=
  let h := histogram (Training.extent xs) (Training.events xs)
  PM.pathCost h (PM.sparse h 11)

theorem ideal (xs : Bytes) : idealBits xs = bodyBits (Training.book xs) xs := by
  rw [idealBits,bodyBits,Training.bits,histogram_price _ (Training.covered xs)]
  rfl

def idealSection (xs : Bytes) :=
  min (store xs).length
    (fee xs.length + (idealBits xs / 8 + if layout xs.length then 7 else 1))

theorem carry_floor (s : Tree) (xs : Bytes) : idealSection xs ≤ (carry s xs).size := by
  have safe : idealSection xs ≤ (store xs).length := Nat.min_le_left ..
  cases s with
  | none => exact safe
  | some b =>
    by_cases depth : b.depth ≤ 11
    · by_cases ok : Supported b.alphabet xs
      · rw [reuse_price depth ok,idealSection,ideal,quote,Nat.zero_add]
        have least : bodyBits (Training.book xs) xs ≤ bodyBits b xs := Training.optimal b depth ok
        by_cases four : layout xs.length = true
        · have := (overhead b xs).1
          unfold streamSize at this
          rw [four,ite_eq_left rfl];omega
        · rw [ite_eq_right four,Bool.eq_false_iff.mpr four,one_size,streamSize];omega
      · have absent : (Proposal.mk b none).score xs = none := by
          cases eq : (Proposal.mk b none).score xs with
          | none => rfl
          | some => exact False.elim (ok (Proposal.scored.mp eq).1)
        simp only [carry,depth,↓reduceIte,Proposal.improve,absent]
        exact safe
    · simp only [carry,depth,↓reduceIte];exact safe

def floor (last : Bool) (xs pool z : Bytes) :=
  3 + min (selectBlock last xs).payload.length (idealSection pool + z.length)

theorem validFloor (last : Bool) (xs pool z : Bytes) (s : Tree) :
    floor last xs pool z ≤ (retain last (selectBlock last xs) pool z s).fee := by
  have low := carry_floor s pool
  rw [retain,floor]
  split
  · dsimp only [coded];omega
  · dsimp only;omega

/-- Generic dispatch also permits the all-zero lower bound as a control. -/
def advise (strong : Bool) (lib : Library) (src : Group.Source) (last : Bool) (xs : Bytes) :
    Retention.Cut.Guide Tree Write :=
  let ts := src.tokens xs
  let pool := Group.pool ts
  let z := Group.pack (Group.groups 0 ts)
  let choice : Choice :=
    ⟨retain last (selectBlock last xs) pool z,(lib pool).filterMap (install last pool z)⟩
  ⟨choice,if strong then floor last xs pool z else 0,
    fun s => by split;exact validFloor last xs pool z s;exact Nat.zero_le _⟩

theorem advise_eq (strong : Bool) (lib : Library) (src : Group.Source) (last : Bool) (xs : Bytes) :
    (advise strong lib src last xs).row = row lib src last xs := rfl

end RCompress.Zstd.Schedule
