import RCompress.Spec.BoundedClip
import RCompress.Cost.ReadyClip

namespace RCompress.Brotli.Micro.Capped
open Wire Rolling

variable {k q : Nat} {c d : Cursor k} {out : LZ.Buffer} {f : Bytes → Option Bytes}

def Below (c : Cursor k) := c.suffix.length < limit c.node

theorem drain (c : Cursor k) : Below c.drain ↔ Below c := by
  obtain ⟨u,bs,live⟩ := c
  cases u with
  | inner => rfl
  | outer s =>
    cases s with
    | payload _ _ _ kind => cases kind <;> rfl
    | _ => rfl

theorem guarded {sent : Bytes} {ys : Bytes} {xs : Bytes} (ok : AtRest c)
    (rep : Idle k sent f c) (hit : f ys = some xs) : Below c := by
  obtain ⟨v,rel,rfl,quiet⟩ := rep
  exact noMore rel ok.1 ok.2.2 ok.2.1 quiet hit

def poll (q : Nat) (c : Cursor k) : Response k :=
  match Micro.poll q c with
  | .parked d => if d.suffix.length < limit d.node then .parked d else .failed
  | other => other

theorem delivery {data : Bundle} {next : Unit → Cursor k}
    (hit : poll q c = .deliver data next) : Micro.poll q c = .deliver data next := by
  unfold poll at hit
  split at hit
  · split at hit <;> contradiction
  · exact hit

theorem stops (hit : poll q c = .parked d) :
    Micro.poll q c = .parked d ∧ Below d := by
  unfold poll at hit
  split at hit
  next p eq =>
    split at hit
    next yes => cases hit;exact ⟨eq,yes⟩
    next => contradiction
  next diff => exact (diff d hit).elim

def collect (q : Nat) (c : Cursor k) (out : LZ.Buffer) : Option (Sink k) :=
  match _h : poll q c with
  | .failed => none
  | .parked d => some ⟨(finalPart d.node).send q 0 out,d.drain⟩
  | .deliver data next => collect q (next ()) (data.send q 0 out)
termination_by score k c.node c.suffix
decreasing_by exact (decreases (delivery _h)).2

def filter (d : Option (Sink k)) : Option (Sink k) := match d with
  | none => none
  | some z => if z.current.suffix.length < limit z.current.node then some z else none

theorem collect_eq (q : Nat) (c : Cursor k) (out : LZ.Buffer) :
    collect q c out = filter (Micro.collect q c out) := by
  rw [collect,← drives,poll]
  cases h : Micro.poll q c with
  | failed => rfl
  | parked done =>
    have eq := drain done
    unfold Below at eq
    by_cases test : done.suffix.length < limit done.node <;>
      simp only [interpret,filter,eq,test,↓reduceIte] <;> split <;> grind
  | deliver data next => exact collect_eq q (next ()) _
termination_by score k c.node c.suffix
decreasing_by exact (decreases h).2

end RCompress.Brotli.Micro.Capped
