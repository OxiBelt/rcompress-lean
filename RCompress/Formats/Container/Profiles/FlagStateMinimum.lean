import RCompress.Formats.Container.Profiles.EditWitness
import RCompress.Core.Numbering

namespace RCompress.Container.Profiles
open RCompress.Container.Stream

/-- An immediate-output converter has already delivered the whole prefix.
    Its saved state alone determines the newly emitted suffix. -/
def Realizes (slots : Nat) :=
  ∃ (save : Bytes → Nat) (resume : Nat → Bytes → Bytes), ∀ x : Bytes,
    save x < slots ∧ ∀ y, resume (save x) y = (convert (x++y)).drop x.length

theorem distinguish :
    ∀ i j : Fin 6,
      (edit (5-i.val) [0,0,0,0,0]).1 = (edit (5-j.val) [0,0,0,0,0]).1 → i = j := by
  decide +kernel

theorem exactStates (slots : Nat) : Realizes slots ↔ 6 ≤ slots := by
  constructor
  · rintro ⟨save,resume,real⟩
    let path := fun i : Fin 6 => List.replicate i.val (0 : UInt8)
    apply (Numbering.numbers 6 (by decide)).minimum (fun i => save (path i)) _ slots
      (fun i => (real _).1)
    intro i j eq
    have same := congrArg (fun s => resume s [0,0,0,0,0]) eq
    rw [(real _).2,(real _).2,pending,pending] at same
    apply distinguish
    simpa only [path,List.length_replicate] using same
  · intro le
    exact ⟨fun x => 5-x.length,fun n y => (edit n y).1,fun x =>
      ⟨by change 5-x.length < slots;omega,fun y => (pending x y).symm⟩⟩

theorem minimumBits (w : Nat) : Realizes (2^w) ↔ 3 ≤ w := by
  rw [exactStates]
  constructor
  · intro fit
    by_cases low : w ≤ 2
    · have le := Nat.pow_le_pow_right (by decide : 0 < 2) low
      omega
    omega
  · intro high
    exact Nat.le_trans (by decide : 6 ≤ 2^3) (Nat.pow_le_pow_right (by decide) high)

end RCompress.Container.Profiles
