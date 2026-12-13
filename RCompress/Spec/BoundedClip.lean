import RCompress.Spec.BoundedInner

namespace RCompress.Brotli.Micro
open Wire Rolling

def AtRest {k : Nat} (c : Cursor k) :=
  Sound c.node ∧ Stuck c.suffix c.node ∧ Flushed c.suffix c.node

variable {k q : Nat} {u : State} {bs : Bits} {c d : Cursor k}

theorem unchanged (off : ¬aligned u = true) : Flushed bs (.outer u) := by
  cases u with
  | payload _ _ _ kind => cases kind <;> (first | contradiction | trivial)
  | _ => trivial

theorem discarded (on : aligned u = true) (xs : Bytes) :
    Sound (.outer (shrink u xs)) ∧ Stuck [] (.outer (shrink u xs)) ∧
      Flushed [] (.outer (shrink u xs)) := by
  cases u with
  | payload _ _ _ kind => cases kind <;> (first | contradiction | exact ⟨trivial,trivial,rfl⟩)
  | _ => contradiction

theorem readyClip (ok : Sound c.node) (still : Stuck c.suffix c.node) (hit : c.clip = some d) :
    AtRest d := by
  obtain ⟨a,bs,live⟩ := c
  cases a with
  | inner t b =>
    cases hit;exact ⟨ok,still,trivial⟩
  | outer u =>
    let base := Rolling.Cursor.mk u bs (working live)
    change (Rolling.clip base).bind (lift k) = some d at hit
    obtain ⟨z,eq,endAt⟩ := Option.bind_eq_some_iff.mp hit
    rw [lift] at endAt
    split at endAt
    next =>
      cases endAt
      rw [Rolling.clip] at eq
      split at eq
      next on =>
        dsimp only [base] at eq
        split at eq
        · cases eq;exact discarded on _
        · contradiction
      next off =>
        cases eq
        exact ⟨ok,still,unchanged off⟩
    next => contradiction

theorem readyDrain (ok : AtRest c) : AtRest c.drain := by
  obtain ⟨node,bs,live⟩ := c
  obtain ⟨a,b,d⟩ := ok
  refine ⟨same a,?_,?_⟩
  · obtain ⟨_,_,rel⟩ := live
    cases rel with
    | @outer u s _ _ => cases u <;> exact b
    | @inner t bank h good _ =>
      change Stuck bs (.inner t (bank.emit _))
      change Stuck bs (.inner t bank) at b
      rw [Stuck,letter_eq good.emit,dist_eq good.emit]
      rwa [Stuck,letter_eq good,dist_eq good] at b
  · cases node with
    | outer u =>
      cases u with
      | payload _ _ _ kind => cases kind <;> exact d
      | _ => trivial
    | inner => trivial

def SafeResponse : Response k → Prop
    | .failed => True
    | .parked done => AtRest done
    | .deliver _ next => Sound (next ()).node

theorem readyPoll (size : Sound c.node) (q : Nat) : SafeResponse (poll q c) := by
  have ok : Certified (pull q c) := drivesReady c.valid size _
  rw [poll];split
  · trivial
  · trivial
  next hit =>
    rw [hit] at ok
    split
    · trivial
    next eq => exact readyClip ok.1 ok.2 eq
  next hit =>
    rw [hit] at ok;exact ok

end RCompress.Brotli.Micro
