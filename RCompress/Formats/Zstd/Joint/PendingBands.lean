import RCompress.Formats.Zstd.Joint.PendingParser

namespace RCompress.Zstd.Joined.Pending.Bands
open Wire RCompress.Zstd.Seq

/-- A pending run of n leading literals crosses an upper bound u
    at the first prefix count max(0,u+1-n). -/
def cuts (n : Nat) (bs : List Band) := bs.map fun b => b.last+1-n

def start (n p : Nat) : List Band → Nat
  | [] => 0
  | b::bs =>
    if n+p ≤ b.last then 0 else max (b.last+1-n) (start n p bs)

variable {n p q : Nat} {bs : List Band}

theorem point (n p : Nat) (bs : List Band) : start n p bs ≤ p ∧
    (start n p bs = 0 ∨ start n p bs ∈ cuts n bs) := by
  induction bs with
  | nil => exact ⟨Nat.zero_le _,.inl rfl⟩
  | cons b bs ih =>
    rw [start,cuts,List.map_cons,List.mem_cons,← cuts]
    split
    · exact ⟨Nat.zero_le _,.inl rfl⟩
    next past =>
      constructor
      · exact Nat.max_le.mpr ⟨by omega,ih.1⟩
      rcases Nat.le_total (start n p bs) (b.last+1-n) with le|le
      · exact .inr (.inl (Nat.max_eq_left le))
      · rw [Nat.max_eq_right le]
        exact ih.2.imp_right Or.inr

theorem stable (low : start n p bs ≤ q) (high : q ≤ p) :
    Band.find (n+q) bs = Band.find (n+p) bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [start] at low
    rw [Band.find,Band.find]
    split at low
    next early =>
      rw [ite_eq_left (by omega : n+q ≤ b.last),ite_eq_left early]
    next later =>
      rw [ite_eq_right (by omega : ¬n+q ≤ b.last),ite_eq_right later,
        ih (Nat.max_le.mp low).2]

theorem sameBand (low : start n p bs ≤ q) (high : q ≤ p) :
    Band.selected bs (n+q) = Band.selected bs (n+p) := by
  rw [Band.selected,Band.selected,stable low high]

def cutSet : Late → List Nat
  | .raw => []
  | .pending _ _ k _ => cuts k litBands

def lower (p : Nat) : Late → Nat
  | .raw => 0
  | .pending _ _ k _ => start k p litBands

theorem valid (x : Late) (p : Nat) : lower p x ≤ p ∧
    (lower p x = 0 ∨ lower p x ∈ cutSet x) := by
  cases x with
  | raw => exact ⟨Nat.zero_le _,.inl rfl⟩
  | pending l m k last => exact point _ _ _

theorem invariant (x : Late) (low : lower p x ≤ q) (high : q ≤ p) :
    x.resolve q = x.resolve p := by
  cases x with
  | raw => rfl
  | pending l m k last =>
    rw [lower] at low
    simp only [Late.resolve,stable low high,sameBand low high]

theorem size (x : Late) : (cutSet x).length ≤ 36 := by
  cases x with
  | raw => exact Nat.zero_le _
  | pending l m k last =>
    rw [cutSet,cuts,List.length_map]
    decide

end RCompress.Zstd.Joined.Pending.Bands
