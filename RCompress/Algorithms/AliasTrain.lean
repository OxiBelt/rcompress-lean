import RCompress.Formats.Deflate.AliasModes

namespace RCompress.Deflate.Variant.Learn
open LZ Wire RCompress.Deflate.Dynamic

def book (mode : Bool) (ts : List Token) := Training.train (sample mode ts)
def data (mode : Bool) (ts : List Token) := wire (book mode ts) mode ts
def mode (ts : List Token) := decide ((data true ts).length < (data false ts).length)
def solve (ts : List Token) := data (mode ts) ts

variable {b : Books} {ts : List Token} {bs tail : Bits}

theorem safe (valid : Ready fixedLL fixedD ts) (f : Bool) :
    Events (book f ts).ll (book f ts).dd ts (data f ts) :=
  sound (trained (fit valid f))

theorem header (f : Bool) (ts : List Token) :
    HeaderSpec .complete (book f ts) (Training.header (book f ts)) :=
  Training.header_ok _

theorem lower (ts : List Token) (f : Bool) : (solve ts).length ≤ (data f ts).length := by
  unfold solve mode
  cases f <;> cases h : decide ((data true ts).length < (data false ts).length) <;>
    simp only [decide_eq_false_iff_not,decide_eq_true_eq] at h <;> omega

theorem optimal (other : Events b.ll b.dd ts bs) :
    (solve ts).length ≤ bs.length := by
  have valid := Repair.fallback other
  obtain ⟨active,minCost⟩ := cover other
  apply Nat.le_trans (lower ts (prefer b))
  rw [data,measure]
  exact Nat.le_trans (price (fit valid _) active) minCost

theorem minimum (valid : Ready fixedLL fixedD ts) :
    Events (book (mode ts) ts).ll (book (mode ts) ts).dd ts (solve ts) ∧
    ∀ other : Books, ∀ bits, Events other.ll other.dd ts bits → (solve ts).length ≤ bits.length :=
  ⟨safe valid _,fun _ _ => optimal⟩

theorem normal (ts : List Token) :
    data false ts = body (Training.train ts).ll (Training.train ts).dd ts := by
  rw [data,book,identity]
  have eq (b : Books) (us : List Token) : wire b false us = body b.ll b.dd us := by
    induction us with
    | nil => rfl
    | cons t us ih => rw [wire,body,ih];cases t <;> simp [encodeOne]
  exact eq _ _

theorem roundtrip {h xs : Bytes} {k : Nat}
    (source : Expands limits h ts xs) (room : xs.length ≤ k) (suffix : Bits) :
    let b := book (mode ts) ts
    expand b.ll b.dd 32768 h k (solve ts++suffix) = some (xs,suffix) :=
  payload_iff.mpr ⟨room,_,⟨_,(minimum (fixed_ready source)).1,source⟩,rfl⟩

end RCompress.Deflate.Variant.Learn
