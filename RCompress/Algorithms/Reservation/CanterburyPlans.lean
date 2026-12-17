import RCompress.Algorithms.Reservation.PolicyReport

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

namespace Study

def split (width : Nat) : Nat → Bytes → List Bytes
  | 0, xs => if xs.isEmpty then [] else [xs]
  | fuel+1, xs =>
    if xs.isEmpty then []
    else xs.take (max 1 width) :: split width fuel (xs.drop (max 1 width))

def packets (width : Nat) (wire : Bytes) := split width wire.length wire

theorem flatten (width fuel : Nat) (xs : Bytes) : (split width fuel xs).flatten = xs := by
  induction fuel generalizing xs with
  | zero => cases xs <;> simp [split]
  | succ fuel ih =>
    rw [split]
    split
    next empty => rw [List.isEmpty_iff.mp empty];rfl
    next => rw [List.flatten_cons,ih,List.take_append_drop]

theorem bounded (width fuel : Nat) (xs : Bytes) (fit : xs.length ≤ fuel) :
    ∀ p ∈ split width fuel xs, 0 < p.length ∧ p.length ≤ max 1 width := by
  induction fuel generalizing xs with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this,split]
  | succ fuel ih =>
    rw [split]
    split
    next => simp
    next nonempty =>
      have pos := List.length_pos_iff.mpr (mt List.isEmpty_iff.mpr nonempty)
      intro p member
      rcases List.mem_cons.mp member with rfl | tail
      · rw [List.length_take];omega
      · exact ih _ (by rw [List.length_drop];omega) p tail

theorem allowed (width : Nat) (wire : Bytes) :
    (packets width wire).flatten = wire ∧
    ∀ p ∈ packets width wire, 0 < p.length ∧ p.length ≤ max 1 width :=
  ⟨flatten ..,bounded _ _ _ (Nat.le_refl _)⟩

theorem full (q : Settings) (s : Standard) (width : Nat) (wire : Bytes) :
    (meter q s.context (ordinary s) false (packets width wire)).output.map Array.toList =
      Brotli.decode s.context (ordinary s) false q.limit wire := by
  rw [(instrument ..).1,decodeEq,(allowed ..).1]

end Study

end RCompress.Brotli.Growth
