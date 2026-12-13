import RCompress.Cost.BurstBill

namespace RCompress.Zstd.FSE.Fields
open Wire

/-- Leading one bits determine which complete bytes can be removed
    while leaving the accumulator untouched. This is a proof measure. -/
def leading : Bits → Nat
  | true::bs => leading bs+1
  | false::_ | [] => 0

def potential (c : FieldCursor) := (leading c.stream-c.word.size)/8

theorem peeled (n : Nat) (bs : Bits) : leading (List.replicate n true++bs) = n+leading bs := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.cons_append,leading,ih];omega

theorem enough (xs ys : Bits) (ok : xs.length ≤ leading (xs++ys)) :
    xs = List.replicate xs.length true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | false => rw [List.cons_append,leading,List.length_cons] at ok;omega
    | true =>
      rw [List.cons_append,leading,List.length_cons] at ok
      rw [List.length_cons,List.replicate_succ,← ih (by omega)]

variable {c d : FieldCursor}

theorem paid (hit : burst c = some d) : potential c = potential d+1 := by
  have same := (optimal.mp hit).1
  have ready : c.word.data+1 = 2^c.word.size := by
    rw [burst] at hit;split at hit
    · assumption
    · contradiction
  have prefixOne : c.word.size ≤ leading d.stream := by
    rw [FieldCursor.stream,same,repeated c.short ready,peeled]
    exact Nat.le_add_right ..
  rw [potential,potential,(covers hit).1,peeled,same];omega

theorem existsBurst (pos : 0 < potential c) : ∃ d, burst c = some d := by
  have goal : c.word.size+8 ≤ leading c.stream := by unfold potential at pos;omega
  rw [FieldCursor.stream] at goal
  have before := enough c.word.bits (unpack c.rest) (by
    have len : c.word.bits.length = c.word.size := low_length ..
    omega)
  rw [show c.word.bits.length = c.word.size from low_length ..] at before
  have high := ones c.word c.valid before
  rw [before,peeled] at goal
  have rest : 8 ≤ leading (unpack c.rest) := by omega
  rw [burst,ite_eq_left high]
  cases eq : c.rest with
  | nil => rw [eq,unpack_nil,leading] at rest;omega
  | cons x xs =>
    rw [eq,unpack_cons] at rest
    have max := enough (octet x) (unpack xs) (by rwa [octet_length])
    rw [octet_length] at max
    have val := congrArg value max
    rw [octet_value] at val
    have byte : x = 255 := UInt8.toNat_inj.mp val
    subst x;exact ⟨_,rfl⟩

theorem unavailable : burst c = none ↔ potential c = 0 := by
  constructor
  · intro no;apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨_,hit⟩ := existsBurst pos;rw [hit] at no;contradiction
  · intro zero
    cases hit : burst c with
    | none => rfl
    | some d => have := paid hit;omega

theorem shrinks (hit : c.read 2 = some (3,d)) : potential d ≤ potential c := by
  have tail : d.rest.length ≤ c.rest.length := (early hit (Nat.le_refl _)).2.1.length_le
  have len := (FieldCursor.tight hit).1
  have eq : c.stream = List.replicate 2 true ++ d.stream := (FieldCursor.form hit).2
  rw [potential,potential,eq,peeled];omega

theorem permanently (no : burst c = none) (hit : c.read 2 = some (3,d)) : burst d = none :=
  unavailable.mpr (Nat.eq_zero_of_le_zero (by rw [← unavailable.mp no];exact shrinks hit))

end RCompress.Zstd.FSE.Fields
