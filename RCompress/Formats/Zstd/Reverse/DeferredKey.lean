import RCompress.Formats.Zstd.Reverse.DeferredAlphabet
import RCompress.Algorithms.Waves.RebaseFamily

namespace RCompress.Zstd.Backward.Deferred
open LZ

structure Fields where
  a : Nat
  b : Nat
  c : Nat
  x : Bool
  y : Bool
  z : Bool
  last : Bool
  reverse : Bool
  deriving Repr, Inhabited, DecidableEq, BEq

def Pattern.fields : Pattern → Fields
  | .nil => ⟨0,0,0,false,false,false,false,false⟩
  | .one a x last => ⟨a,0,0,x,false,false,last,false⟩
  | .two a b x y last => ⟨a,b,0,x,y,false,last,false⟩
  | .three a b c x y z last f => ⟨a,b,c,x,y,z,last,f⟩

def Fields.restore (p : Fields) : Pattern :=
  if p.a = 0 then .nil
  else if p.b = 0 then .one p.a p.x p.last
  else if p.c = 0 then .two p.a p.b p.x p.y p.last
  else .three p.a p.b p.c p.x p.y p.z p.last p.reverse

def Fields.Fit (cap : Nat) (p : Fields) := p.a ≤ cap ∧ p.b ≤ cap ∧ p.c ≤ cap

variable {cap : Nat} {s : Pattern}

theorem Pattern.bounds (fit : s.Fits cap) : Fields.Fit cap s.fields := by
  cases s <;> simp [Pattern.Fits,Pattern.targets,Fields.Fit,Pattern.fields] at * <;> grind

theorem Pattern.round (fit : s.Fits cap) : s.fields.restore = s := by
  cases s <;> simp [Pattern.Fits,Pattern.targets,Fields.restore,Pattern.fields] at * <;> grind

theorem Pattern.input {t : Token} {xs : List Token} {v h : Bytes}
    (ok : Expands Group.limits h (t::xs) v) (room : Wave.Rebase.required (t::xs) ≤ cap) :
    match t with
    | .lit _ => True
    | .copy d _ => 0 < d ∧ d ≤ cap := by
  obtain ⟨_,_,first,_,_⟩ := expands_cons.mp ok
  cases t with
  | lit => trivial
  | copy d n =>
    exact ⟨first.2.2.1,Nat.le_trans (Nat.le_max_left ..) room⟩

theorem Pattern.within {ts : List Token} {v h : Bytes}
    (ok : Expands Group.limits h ts v) (room : Wave.Rebase.required ts ≤ cap) :
    (Pattern.scan ts).Fits cap := by
  induction ok with
  | nil => simp [Pattern.scan,Pattern.Fits,Pattern.targets]
  | @cons h t ts a b first tail ih =>
    have active := Pattern.input (Expands.cons first tail) room
    have rest := ih (Nat.le_trans (show Wave.Rebase.required ts ≤ Wave.Rebase.required (t::ts) by
      cases t <;> simp [Wave.Rebase.required] <;> omega) room)
    change (Pattern.update t (Pattern.scan ts)).Fits cap
    generalize Pattern.scan ts = x at *
    cases t <;> cases x <;>
      simp [Pattern.Fits,Pattern.targets,Pattern.update,Pattern.copy,Pattern.lit] at * <;>
      grind [Pattern.targets]

end RCompress.Zstd.Backward.Deferred
