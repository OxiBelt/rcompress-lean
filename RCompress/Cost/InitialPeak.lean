import RCompress.Cost.GroupCurve
import RCompress.Cost.GroupProbe

namespace RCompress.Brotli.Common
open Retention Resize

def freeCut (d peak : Nat) : List Client → Nat
  | [] => d
  | x::xs =>
    if x.noWords then freeCut d peak xs
    else min (peak-size x.initial) (freeCut d peak xs)

def baseline (d : Nat) (xs : List Client) :=
  optimalCut d (xs++[probe d (freeCut d (price xs .sequential 0) xs)])

variable {d c peak : Nat} {xs : List Client} {x : Client}

theorem cut_bound (d peak : Nat) (xs : List Client) : freeCut d peak xs ≤ d := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons y ys ih => rw [freeCut];split <;> omega

theorem at_zero (xs : List Client) :
    price xs .sequential 0 = 0 ∨ ∃ j, 10 ≤ j ∧ price xs .sequential 0 = size j := by
  induction xs with
  | nil => exact .inl rfl
  | cons x xs ih =>
    rw [next,Use.add]
    have low : 10 ≤ x.choose 0 := by
      rw [Client.choose,ite_eq_left (.inl rfl)]
      exact Nat.le_max_left ..
    by_cases le : price xs .sequential 0 ≤ x.load 0
    · exact .inr ⟨_,low,Nat.max_eq_left le⟩
    rw [Nat.max_eq_right (Nat.le_of_not_ge le)]
    exact ih

theorem room {j : Nat} (high : 10 ≤ j) (ok : x.Valid d) (yes : x.Has d c)
    (low : x.load 0 ≤ size j) (word : ¬ x.noWords) :
    x.load c ≤ size j ↔ c ≤ size j-size x.initial := by
  by_cases z : c = 0
  · subst c;exact iff_of_true low (Nat.zero_le _)
  have pos := Nat.pos_of_ne_zero z
  have on := Client.can_move word pos yes
  have eq : x.load 0 = size x.initial := by
    rw [Client.load,Client.choose,ite_eq_left (.inl rfl),movable_start ok.2.2.2 ok.1 on]
  rw [eq] at low
  rw [Client.load,Client.choose,ite_eq_right (not_or.mpr ⟨z,word⟩),
    Retention.compare high,← le_size high]
  omega

theorem threshold {j : Nat} (high : 10 ≤ j) (ok : Valid d xs) (yes : Supports d c xs)
    (low : price xs .sequential 0 ≤ size j) :
    price xs .sequential c ≤ size j ↔ c ≤ freeCut d (size j) xs := by
  induction xs with
  | nil => exact iff_of_true (Nat.zero_le _) yes.1
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    obtain ⟨a,b⟩ := cons.mp yes
    rw [next,Use.add,Nat.max_le] at low
    rw [next,Use.add,Nat.max_le,ih tail b low.2,freeCut]
    split
    next plain =>
      have eq : x.load c = x.load 0 := by simp [Client.load,Client.choose,plain]
      rw [eq,and_iff_right low.1]
    next needed =>
      rw [room high head a low.1 needed,Nat.le_min]

theorem zero_price (ok : Valid d xs) (yes : Supports d c xs) :
    price xs .sequential c ≤ price xs .sequential 0 ↔
      c ≤ freeCut d (price xs .sequential 0) xs := by
  rcases at_zero xs with zero|⟨j,lo,eq⟩
  · cases xs with
    | nil => exact iff_of_true (Nat.le_refl _) yes.1
    | cons y ys =>
      rw [next,Use.add] at zero
      have base := (Client.least (List.forall_mem_cons.mp ok).1
        (Client.zero (List.forall_mem_cons.mp ok).1)).1.2.1
      have big := Nat.pow_le_pow_right (by decide : 0 < 2) base
      unfold Client.load size at zero
      omega
  · rw [eq]
    exact threshold lo ok yes (Nat.le_of_eq eq)

end RCompress.Brotli.Common
