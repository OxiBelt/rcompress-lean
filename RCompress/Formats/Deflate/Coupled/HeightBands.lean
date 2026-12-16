import RCompress.Formats.Deflate.Coupled.WidthFloor
import RCompress.Formats.Deflate.Coupled.CapacityCases

namespace RCompress.Deflate.Coupled.Band
open RCompress.Deflate.Dynamic RCompress.Deflate.Dynamic.Floor Wire PrefixCode

variable {b : Books} {m : Metadata} {bs : Bits} {x : UInt8}

def heightKey (m : Metadata) := 10-m.fields.length/2

theorem levels (path : Widths m.alphabet none (b.literals++b.distances) bs)
    (legal : Legal .complete b.literals b.distances)
    (len : 257 ≤ b.literals.length) (tail : 1 ≤ b.distances.length)
    (cap : m.fields.length ≤ 19) (lit : 0 < width b.literals x.toNat)
    (small : 17+3*m.fields.length+bs.length+width b.literals x.toNat+
      width b.literals 256 ≤ 96) :
    1 ≤ heightKey m ∧ heightKey m ≤ 4 ∧ Levels (2^heightKey m) bs.length := by
  have on := low path lit
  have req := fieldRequirements (b := b) len tail path legal
  have stop := legal.1
  unfold heightKey
  have lower : 12 ≤ m.fields.length := by
    by_cases tiny : m.fields.length < 8
    · have := manyLeaves path legal tiny;omega
    by_cases tall : m.fields.length < 12
    · have h := threshold path legal len tail (by omega) (by omega)
      unfold minimumCharge at h
      repeat' first | omega | split at h
    omega
  refine ⟨by omega,by omega,?_⟩
  have t : 10-m.fields.length/2 = 1 ∨ 10-m.fields.length/2 = 2 ∨
      10-m.fields.length/2 = 3 ∨ 10-m.fields.length/2 = 4 := by omega
  rcases t with h|h|h|h <;> rw [h] <;> unfold Levels <;> omega

theorem distinct {xs : List Nat} {i j : Nat} (one : 0 < width xs i)
    (two : 0 < width xs j) (lt : i < j) : 2 ≤ Floor.support xs := by
  induction xs generalizing i j with
  | nil => simp [width] at one
  | cons x xs ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        have pos : 0 < x := one
        have prev := sizePos (xs := xs) (i := j) two
        simp [Floor.support,pos] at prev ⊢
        omega
      | succ i =>
        have := ih (i := i) (j := j) one two (by omega)
        simp only [Floor.support,List.countP_cons] at this ⊢
        omega

theorem supports (path : Widths m.alphabet none (b.literals++b.distances) bs)
    (legal : Legal .complete b.literals b.distances)
    (lit : 0 < width b.literals x.toNat) (h : 1 ≤ heightKey m)
    (high : heightKey m ≤ 4) :
    2^heightKey m ≤ Floor.support b.literals ∧
    (2^heightKey m = 2 ∨ Floor.support b.distances = 0 ∨
      2^heightKey m ≤ Floor.support b.distances) := by
  by_cases single : heightKey m = 1
  · rw [single]
    exact ⟨distinct lit legal.1 x.toNat_lt,.inl rfl⟩
  obtain ⟨left,right⟩ := List.forall_mem_append.mp (height path)
  have low : 2 ≤ heightKey m := by omega
  have tall : heightKey m ≤ 15 := by omega
  have nonempty := sizePos lit
  exact ⟨(leaves low tall left legal.2.1).resolve_left (by omega),
    .inr (leaves low tall right legal.2.2)⟩

end RCompress.Deflate.Coupled.Band
