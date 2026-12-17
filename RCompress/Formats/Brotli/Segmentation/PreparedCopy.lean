import RCompress.Formats.Brotli.Segmentation.CompleteTable
import RCompress.Formats.Brotli.Segmentation.JointExecution

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

/-- The read function takes context, base length and ordinal, in that order. -/
abbrev Resolver := Nat → Nat → Nat → Option Bytes

def Faithful (s : Sources) (r : Resolver) : Prop :=
  ∀ ctx n id, r ctx n id = (s.order ctx).bind (fun ds => lookup n ds id)

theorem shelfFaithful (m : Layout) (limit : Nat) (s : Sources) :
    Faithful s (Shelf.read m (Shelf.prepare m limit s) s.contexts) :=
  Shelf.readEq m limit s

namespace Resolver

def transfer (r : Resolver) (e : Environment) (h : History) (v : Reference) (k : Nat) :
    Option History := do
  let span := h.available e.window+e.sources.lz.size
  if v.distance ≤ span then copy e h v k
  else if 4 ≤ v.length ∧ v.length ≤ 31 then
    let bytes ← r v.context v.length (v.distance-span-1)
    if bytes.length ≤ k then return h.put bytes
    else none
  else none

def command (r : Resolver) (e : Environment) (h : History) (k : Nat) (op : Instruction) :=
  let after := h.put op.literals
  match op.reference with
  | none => some after
  | some ref => transfer r e after ref (k-op.literals.length)

variable {e : Environment} {r : Resolver}

theorem transferEq (ok : Faithful e.sources r) (h : History) (v : Reference) (k : Nat) :
    transfer r e h v k = copy e h v k := by
  rw [transfer]
  split
  · rfl
  next outside =>
    unfold Faithful at ok
    rw [copy]
    simp only [ite_eq_right (by omega : v.distance ≠ 0),ite_eq_right outside,ok,Nat.sub_sub,
      Option.bind_eq_bind,Option.bind_assoc]

theorem commandEq (ok : Faithful e.sources r) : command r e = issue e := by
  funext h k op
  simp only [command,issue,transferEq ok]
  cases op.reference <;> rfl

end Resolver

end Tile

end RCompress.Brotli.Segment
