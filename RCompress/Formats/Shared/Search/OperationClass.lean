import RCompress.Formats.Shared.Search.AffixSplit
import RCompress.Formats.Brotli.Scalars.MatchCampaign

namespace RCompress.Shared.Search
open Brotli Brotli.Scalars

/-- Group the wire shifts by mode. A fixed action also handles any
    out-of-range shift present in a user-constructed Lean value. -/
inductive Family where
  | fixed (a : Action)
  | moving (every : Bool)
  deriving DecidableEq, Repr

structure Class where
  lead : Bytes
  family : Family
  trail : Bytes
  deriving DecidableEq, Repr

def Family.op (f : Family) (p : Parameter) : Action :=
  match f with
  | .fixed a => a
  | .moving false => .first (.shift p.val)
  | .moving true => .all (.shift p.val)

def Family.split : Action → Family × Parameter
  | .first (.shift k) =>
    if h : k < 65536 then (.moving false,⟨k,h⟩) else (.fixed (.first (.shift k)),0)
  | .all (.shift k) =>
    if h : k < 65536 then (.moving true,⟨k,h⟩) else (.fixed (.all (.shift k)),0)
  | a => (.fixed a,0)

def Class.atParam (c : Class) (p : Parameter) : Transform := ⟨c.lead,c.family.op p,c.trail⟩
def classify (t : Transform) : Class × Parameter :=
  let a := Family.split t.op
  (⟨t.lead,a.1,t.trail⟩,a.2)

theorem recover (a : Action) : (Family.split a).1.op (Family.split a).2 = a := by
  cases a with
  | first op | all op =>
    cases op with
    | ferment => rfl
    | shift p => by_cases h : p < 65536 <;> simp [Family.split,h,Family.op]
  | _ => rfl

theorem recoverTransform (t : Transform) : (classify t).1.atParam (classify t).2 = t := by
  simp [classify,Class.atParam,recover]

def Family.extent (f : Family) (n : Nat) :=
  match f with
  | .fixed (.omitFirst k) | .fixed (.omitLast k) => n-k
  | _ => n

def Class.extent (c : Class) (n : Nat) := c.lead.length+c.family.extent n+c.trail.length

theorem Family.effectLength (f : Family) (p : Parameter) (xs : Bytes) :
    ((f.op p).run xs).length = f.extent xs.length := by
  cases f with
  | moving mode => cases mode <;> simp [op,Action.run,units_length,extent]
  | fixed a => cases a <;> simp [op,Action.run,units_length,extent]

theorem Class.lookup {c : Class} {p : Parameter} {xs ys : Bytes} :
    (c.atParam p).run xs = ys ↔
      peel c.lead c.trail ys = some ((c.family.op p).run xs) := by
  rw [peel_iff];exact eq_comm

theorem Class.length (c : Class) (p : Parameter) (xs : Bytes) :
    ((c.atParam p).run xs).length = c.extent xs.length := by
  simp only [Class.atParam,Transform.run,List.length_append,Family.effectLength,extent]

end RCompress.Shared.Search
