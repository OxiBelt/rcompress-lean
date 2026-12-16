import RCompress.Formats.Zstd.Reverse.OffsetRealization
import RCompress.Formats.Zstd.Assignments
import RCompress.Formats.Zstd.Group
import RCompress.Oracle.Paths

namespace RCompress.Zstd.Backward
open LZ

def tokens (xs : List Tagged) := xs.map Prod.fst
def tags (xs : List Tagged) := xs.map Prod.snd

/-- Forward requests group each preceding literal count with an actual distance.
    No trail entry is emitted for trailing literals. -/
def asks (n : Nat) : List Token → List Zstd.Request
  | [] => []
  | .lit _::ts => asks (n+1) ts
  | .copy d _::ts => ⟨n,d⟩::asks 0 ts

def offsets : List Tagged → List Nat
  | [] => []
  | (.lit _,_)::xs => offsets xs
  | (.copy ..,v)::xs => v::offsets xs

def fill : List Token → List Nat → List Tagged
  | [],_ => []
  | .lit b::ts,vs => (.lit b,0)::fill ts vs
  | .copy d n::ts,v::vs => (.copy d n,v)::fill ts vs
  | .copy d n::ts,[] => (.copy d n,0)::fill ts []

theorem tokens_fill (ts : List Token) (vs : List Nat) : tokens (fill ts vs) = ts := by
  induction ts generalizing vs with
  | nil => rfl
  | cons t ts ih =>
    cases t <;> cases vs <;> rw [fill,tokens,List.map_cons,← tokens,ih]

variable {xs : List Tagged} {ts : List Token} {vs : List Nat} {r t : Repeats} {n : Nat}

theorem erase (ok : Runs r n xs t) : Realizes r (asks n (tokens xs)) (offsets xs) t := by
  induction ok with
  | nil => exact .nil _
  | lit _ _ ih => exact ih
  | copy _ step eq _ ih => exact .cons step eq ih

theorem fields (ok : Runs r n xs t) : fill (tokens xs) (offsets xs) = xs := by
  induction ok with
  | nil => rfl
  | lit _ _ ih => exact congrArg (_ :: ·) ih
  | copy _ _ _ _ ih => exact congrArg (_ :: ·) ih

theorem recover_path (ok : Realizes r (asks n ts) vs t) :
    Runs r n (fill ts vs) t ∧ offsets (fill ts vs) = vs := by
  induction ts generalizing r n vs with
  | nil =>
    rw [asks] at ok
    cases ok;exact ⟨.nil ..,rfl⟩
  | cons tag ts ih =>
    cases tag with
    | lit b =>
      obtain ⟨valid,eq⟩ := ih (n := n+1) ok
      exact ⟨.lit b valid,eq⟩
    | copy d k =>
      rw [asks] at ok
      cases ok with
      | cons step dist tail =>
        obtain ⟨valid,eq⟩ := ih tail
        exact ⟨.copy k step dist valid,congrArg (_ :: ·) eq⟩

theorem recovered (ok : Runs r n xs t) : List.zip (tokens xs) (tags xs) = xs := by
  induction ok with
  | nil => rfl
  | lit _ _ ih => exact congrArg (_ :: ·) ih
  | copy _ _ _ _ ih => exact congrArg (_ :: ·) ih

end RCompress.Zstd.Backward
