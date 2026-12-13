import RCompress.Cost.RunPrice
import RCompress.Cost.RunAdversary

namespace RCompress.Zstd.FSE.Fields
open Wire Online

def witness (m : Nat) := FieldCursor.begin (List.replicate m 255 ++ [0])

theorem horizon (m : Nat) : potential (witness m) = m := by
  have blocks := blockRun ⟨0,0⟩ (by unfold Reservoir.Valid;decide) (by decide)
    (by decide) m [0]
  change count (witness m) =
    ⟨(count (FieldCursor.begin [0])).single,(count (FieldCursor.begin [0])).full + m⟩ at blocks
  have low : potential (FieldCursor.begin [0]) = 0 := rfl
  rw [← (counted _).1,blocks,(counted (FieldCursor.begin [0])).1,low,Nat.zero_add]

theorem witness_ok (m : Nat) :
    skipOnce 0 (witness m) = some (12*m,⟨⟨0,6⟩,[],by unfold Reservoir.Valid;decide,by decide⟩) := by
  rw [skipOnce_eq,skip_eq,witness,FieldCursor.begin,many _ _ _ (by decide),Nat.zero_add,scalar]
  rw [show (FieldCursor.mk ⟨0,0⟩ [0] (by unfold Reservoir.Valid;decide) (by decide)).read 2 =
    some (0,⟨⟨0,6⟩,[],by unfold Reservoir.Valid;decide,by decide⟩) from rfl]
  rfl

theorem tight {r : Rates} {D : Nat} (discount : D+r.byte = 4*r.pair)
    (a : 0 < r.start) (d : 0 < D) (policy : Nat → Bool) :
    let t := threshold r.start D
    let bound := rate r.start D t
    ∃ c, potential c > 0 ∧
      (charge r t c - common r c)*bound.denominator ≤
        (offline r c - common r c)*bound.numerator ∧
      (offline r c - common r c)*bound.numerator ≤
        loss r.start D policy (potential c)*bound.denominator := by
  obtain ⟨m,pos,cap,lower⟩ := critical a d policy
  refine ⟨witness m,?_,?_⟩
  · rw [horizon];unfold oracle at pos
    apply Nat.pos_of_ne_zero
    intro zero;subst m;simp at pos
  · rw [splitCost discount,optimum discount,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,horizon]
    exact ⟨cap,lower⟩

end RCompress.Zstd.FSE.Fields
