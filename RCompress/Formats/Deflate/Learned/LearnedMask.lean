import RCompress.Formats.Deflate.Learned.LearnedHorizon

namespace RCompress.Deflate.Learned.Reach
open LZ Wave Wave.Joint

def encode : List Nat → Nat
  | [] => 0
  | n::ns => 2^(n-1) ||| encode ns

def mask (b : Model) (cap : Nat) := encode (sizes b cap)

theorem decode (ns : List Nat) (i : Nat) :
    (encode ns).testBit i ↔ ∃ n ∈ ns, n-1 = i := by
  induction ns with
  | nil => simp [encode]
  | cons n ns ih =>
    simp only [encode,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
      ih,List.mem_cons]
    constructor
    · rintro (yes|⟨j,hit,eq⟩)
      · exact ⟨n,.inl rfl,yes⟩
      · exact ⟨j,.inr hit,eq⟩
    · rintro ⟨j,rfl|hit,eq⟩
      · exact .inl eq
      · exact .inr ⟨j,hit,eq⟩

theorem occupied (b : Model) (cap i : Nat) :
    (mask b cap).testBit i ↔ Possible b cap (i+1) := by
  rw [mask,decode]
  simp only [mem]
  constructor
  · rintro ⟨n,ok,rfl⟩
    rwa [Nat.sub_add_cancel (range ok).1]
  · exact fun h => ⟨_,h,Nat.add_sub_cancel ..⟩

theorem width (b : Model) (cap : Nat) :
    mask b cap < 2^radius b cap := by
  apply Nat.lt_of_not_ge
  intro ge
  obtain ⟨i,large,live⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow ge
  have small : i+1 ≤ radius b cap :=
    (least _).mp (Nat.le_refl _) _ ((occupied b cap i).mp live)
  omega

theorem clash (b : Model) (cap m : Nat) :
    mask b cap &&& m ≠ 0 ↔ ∃ n, Possible b cap n ∧ m.testBit (n-1) := by
  constructor
  · intro yes
    obtain ⟨i,seen⟩ := Nat.exists_testBit_of_ne_zero yes
    rw [Nat.testBit_and,Bool.and_eq_true,occupied] at seen
    exact ⟨i+1,seen.1,by simpa using seen.2⟩
  · rintro ⟨n,ok,set⟩ eq
    have h := congrArg (fun x => Nat.testBit x (n-1)) eq
    simp only [Nat.testBit_and,Nat.zero_testBit,set,Bool.and_true] at h
    have live := (occupied b cap (n-1)).mpr (by rwa [Nat.sub_add_cancel (range ok).1])
    simp [live] at h

end RCompress.Deflate.Learned.Reach
