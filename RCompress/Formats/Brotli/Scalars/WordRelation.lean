import RCompress.Formats.Brotli.Scalars.StablePartition

namespace RCompress.Brotli.Scalars

/-- Unit effects, written without an executable bit update. The first
    mode consumes its first group even when that group is inert. -/
inductive Effects (every : Bool) (n : Nat) : List Bytes → List Bytes → Prop where
  | empty : Effects every n [] []
  | stop {p q ps} : every = false → Changes n p q →
      Effects every n (p::ps) (q::ps)
  | next {p q ps qs} : every = true → Changes n p q → Effects every n ps qs →
      Effects every n (p::ps) (q::qs)

def Rewrites (every : Bool) (n : Nat) (xs ys : Bytes) :=
  ∃ ps qs, Partition ps ∧ Effects every n ps qs ∧ xs = ps.flatten ∧ ys = qs.flatten

theorem mapAll (n : Nat) (ps : List Bytes) : act true n ps = ps.map (move n) := by
  cases ps <;> rfl

theorem acts (every : Bool) (n : Nat) (ps : List Bytes) :
    Effects every n ps (act every n ps) := by
  induction ps with
  | nil => exact .empty
  | cons p ps ih =>
    have scalar := (exact n p _).mp rfl
    cases every with
    | false => exact .stop rfl scalar
    | true =>
      rw [mapAll,List.map_cons]
      rw [mapAll] at ih
      exact .next rfl scalar ih

theorem evaluate {every : Bool} {n : Nat} {ps qs : List Bytes}
    (steps : Effects every n ps qs) : act every n ps = qs := by
  induction steps with
  | empty => rfl
  | stop mode changed =>
    rw [mode,act,(exact ..).mpr changed];rfl
  | next mode changed _ ih =>
    rw [mode,mapAll] at ih
    rw [mode,mapAll,List.map_cons,(exact ..).mpr changed,ih]

theorem exactWord (every : Bool) (n : Nat) (xs ys : Bytes) :
    applyShift every n xs = ys ↔ Rewrites every n xs ys := by
  constructor
  · rintro rfl
    exact ⟨_,_,(splitCorrect xs).1,acts every n _,(splitCorrect xs).2.symm,rfl⟩
  · rintro ⟨ps,qs,p,e,rfl,rfl⟩
    rw [applyShift,canonical p,evaluate e]

end RCompress.Brotli.Scalars
