import RCompress.Spec.LZ
import RCompress.Pipeline.Waves
import RCompress.Formats.Zstd.Group
import RCompress.Formats.Deflate.Tables
import RCompress.Reference.Scalar

namespace RCompress.Zstd.Backward.Fuse
open LZ

inductive Coalesces : List Token → List Token → Prop where
  | nil : Coalesces [] []
  | push {ts us} (t) : Coalesces ts us → Coalesces (t::ts) (t::us)
  | join {ts us d x y} : Coalesces ts (.copy d y::us) →
      Coalesces (.copy d x::ts) (.copy d (x+y)::us)

def add : Token → List Token → List Token
  | .copy d n,.copy e m::ts =>
    if d = e then .copy d (n+m)::ts else .copy d n::.copy e m::ts
  | t,ts => t::ts

def fold (ts : List Token) := ts.foldr add []

variable {ts us : List Token} {p : Limits} {h v : Bytes}

theorem related (ts : List Token) : Coalesces ts (fold ts) := by
  induction ts with
  | nil => exact .nil
  | cons t ts ih =>
    change Coalesces _ (add t (fold ts))
    generalize fold ts = z at *
    cases t with
    | lit b => exact .push _ ih
    | copy d n =>
      cases z with
      | nil => exact .push _ ih
      | cons a z =>
        cases a with
        | lit b => exact .push _ ih
        | copy e m =>
          rw [add]
          split
          next same => subst e;exact .join ih
          next => exact .push _ ih

theorem pair {d x y : Nat}
    (ok : Expands p h (.copy d x::.copy d y::ts) v)
    (fit : v.length ≤ p.maxLength) :
    Expands p h (.copy d (x+y)::ts) v := by
  obtain ⟨a,_,⟨⟨cap,pos,lo,_⟩,ha,one⟩,rest,rfl⟩ := expands_cons.mp ok
  obtain ⟨b,c,⟨_,hb,two⟩,tail,rfl⟩ := expands_cons.mp rest
  simp only [List.length_append,ha,hb] at fit
  rw [← List.append_assoc]
  rw [List.append_assoc] at tail
  exact .cons ⟨⟨cap,by omega,by omega,by omega⟩,by rw [List.length_append,ha,hb],
    one.append two⟩ tail

theorem Coalesces.expands (change : Coalesces ts us) (ok : Expands p h ts v)
    (fit : v.length ≤ p.maxLength) : Expands p h us v := by
  induction change generalizing h v with
  | nil => exact ok
  | push t _ ih =>
    obtain ⟨a,b,one,next,rfl⟩ := expands_cons.mp ok
    rw [List.length_append] at fit
    exact .cons one (ih next (by omega))
  | join _ ih =>
    obtain ⟨a,b,one,next,rfl⟩ := expands_cons.mp ok
    apply pair _ fit
    exact .cons one (ih next (by rw [List.length_append] at fit;omega))

theorem equivalent (ok : Expands Group.limits h ts v) (fit : v.length ≤ 131072) :
    Expands Group.limits h (fold ts) v := (related ts).expands ok fit

def long : List Token := [.lit 0,.copy 1 256,.copy 1 3]

set_option maxRecDepth 8192 in
theorem counterexample :
    LZ.decode Deflate.limits [] long = some (List.replicate 260 0) ∧
    LZ.decode Deflate.limits [] (fold long) = none ∧
    LZ.decode Group.limits [] (fold long) = some (List.replicate 260 0) := by
  decide +kernel

end RCompress.Zstd.Backward.Fuse
