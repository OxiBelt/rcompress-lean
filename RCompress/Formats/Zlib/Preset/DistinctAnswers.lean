import RCompress.Formats.Zlib.Preset.ConsensusScope

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

inductive Answer
  | absent
  | single (out : Bytes)
  | ambiguous
  deriving Repr, BEq, DecidableEq

/-- Characterize a set of possible output byte strings. Several sources
    of an identical output contribute one value. -/
def Answer.Exact (p : Bytes → Prop) : Answer → Prop
  | .absent => ∀ y, ¬p y
  | .single x => ∀ y, p y ↔ y = x
  | .ambiguous => ∃ x y, p x ∧ p y ∧ x ≠ y

def Answer.add (a : Answer) (result : Option Bytes) : Answer :=
  match a,result with
  | .ambiguous,_ => .ambiguous
  | x,none => x
  | .absent,some x => .single x
  | .single x,some y => if x = y then .single x else .ambiguous

namespace Answer
variable {p q : Bytes → Prop} {a b : Answer}

theorem congruent (ok : a.Exact p) (eq : ∀ y, p y ↔ q y) : a.Exact q := by
  rw [←funext (fun y => propext (eq y))]
  exact ok

theorem unique (x : a.Exact p) (y : b.Exact p) : a = b := by
  have clash {z : Bytes} (one : Exact p (.single z)) (many : Exact p .ambiguous) : False := by
    obtain ⟨a,b,i,j,ne⟩ := many
    exact ne (((one _).mp i).trans ((one _).mp j).symm)
  cases a with
  | absent =>
    cases b with
    | absent => rfl
    | single z => exact (x z ((y z).mpr rfl)).elim
    | ambiguous => obtain ⟨u,_,h,_⟩ := y;exact (x u h).elim
  | single z =>
    cases b with
    | absent => exact (y z ((x z).mpr rfl)).elim
    | single u => exact congrArg single ((y z).mp ((x z).mpr rfl))
    | ambiguous => exact (clash x y).elim
  | ambiguous =>
    cases b with
    | absent => obtain ⟨u,_,h,_⟩ := x;exact (y u h).elim
    | single _ => exact (clash y x).elim
    | ambiguous => rfl

theorem initial : Answer.absent.Exact (fun _ => False) := fun _ => id

theorem extend (ok : a.Exact p) (r : Option Bytes) :
    (a.add r).Exact (fun x => p x ∨ r = some x) := by
  cases r with
  | none =>
    have leave : a.add none = a := by cases a <;> rfl
    rw [leave]
    exact congruent ok (by simp)
  | some x =>
    cases a with
    | absent =>
      intro y
      exact ⟨fun h => h.elim (fun old => (ok _ old).elim) (fun e => (Option.some.inj e).symm),
        fun e => .inr (congrArg some e.symm)⟩
    | single y =>
      rw [add]
      split
      next eq =>
        subst y
        intro z
        change (p z ∨ some x = some z) ↔ z = x
        rw [ok z,Option.some.injEq]
        exact ⟨fun h => h.elim id Eq.symm,Or.inl⟩
      next ne => exact ⟨y,x,.inl ((ok y).mpr rfl),.inr rfl,ne⟩
    | ambiguous =>
      obtain ⟨y,z,hy,hz,ne⟩ := ok
      exact ⟨y,z,.inl hy,.inl hz,ne⟩

end Answer

end Catalogue

end RCompress.Zlib.Preset
