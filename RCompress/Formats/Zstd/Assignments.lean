import RCompress.Formats.Zstd.Repeat
import RCompress.Oracle.Optimal

/-!
A fixed LZ parse determines literal counts and actual distances. Even
then, several offset-value assignments may be possible. This independent
oracle keeps all of them and includes the terminal state in the result.
-/
namespace RCompress.Zstd

structure Request where
  literals : Nat
  distance : Nat
  deriving Repr, DecidableEq

abbrev Assignment := List Nat × Repeats

inductive Realizes : Repeats → List Request → List Nat → Repeats → Prop where
  | nil (r) : Realizes r [] [] r
  | cons {r s t q qs v vs} :
    Transition r q.literals v s → s.first = q.distance →
    Realizes s qs vs t → Realizes r (q :: qs) (v :: vs) t

def assignments (r : Repeats) : List Request → List Assignment
  | [] => [([],r)]
  | q :: qs =>
    (aliases r q.literals q.distance).flatMap fun (v,s) =>
      (assignments s qs).map fun (vs,t) => (v :: vs,t)

variable {r s t : Repeats} {q : Request} {qs : List Request} {v : Nat} {vs : List Nat}

theorem assignments_iff :
    (vs,t) ∈ assignments r qs ↔ Realizes r qs vs t := by
  induction qs generalizing r vs with
  | nil =>
    constructor
    · simp [assignments]
      rintro rfl rfl
      exact .nil _
    · intro e
      cases e
      exact List.mem_cons_self ..
  | cons q qs ih =>
    rw [assignments, List.mem_flatMap]
    constructor
    · rintro ⟨⟨x,s⟩, head, mem⟩
      obtain ⟨⟨ys,u⟩, tail, eq⟩ := List.mem_map.mp mem
      cases eq
      obtain ⟨step, offset⟩ := alias_iff.mp head
      exact .cons step offset (ih.mp tail)
    · intro spec
      cases spec with
      | cons step offset tail =>
        exact ⟨_, alias_iff.mpr ⟨step,offset⟩, List.mem_map.mpr ⟨_, ih.mpr tail, rfl⟩⟩

theorem Realizes.positive (ok : Realizes r qs vs t) (pos : r.Positive) : t.Positive := by
  induction ok with
  | nil => exact pos
  | cons e _ _ ih => exact ih (e.positive pos)

theorem assignment_bound (r : Repeats) (qs : List Request) :
    (assignments r qs).length ≤ 4^qs.length := by
  induction qs generalizing r with
  | nil => simp [assignments]
  | cons q qs ih =>
    rw [assignments, List.length_cons, Nat.pow_succ']
    refine Nat.le_trans (LZ.flatMap_bound _ _ _ ?_) (Nat.mul_le_mul_right _ (alias_bound ..))
    rintro ⟨v,s⟩ _
    rw [List.length_map]
    exact ih s

def possible (qs : List Request) := ∀ q ∈ qs, 0 < q.distance

theorem assignments_ne (r : Repeats) (ok : possible qs) : assignments r qs ≠ [] := by
  induction qs generalizing r with
  | nil => simp [assignments]
  | cons q qs ih =>
    have raw := raw_alias r q.literals (ok q (by simp))
    have tail := ih ⟨q.distance,r.first,r.second⟩ (fun x hx => ok x (by simp [hx]))
    obtain ⟨y, mem⟩ := List.exists_mem_of_ne_nil _ tail
    rw [assignments]
    exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨_, raw, List.mem_map.mpr ⟨y,mem,rfl⟩⟩)

def choose (r : Repeats) (qs : List Request) (ok : possible qs) (price : Assignment → Nat) :=
  (assignments r qs).minOn price (assignments_ne r ok)

theorem choose_valid (r : Repeats) (ok : possible qs) (price : Assignment → Nat) :
    Realizes r qs (choose r qs ok price).1 (choose r qs ok price).2 :=
  assignments_iff.mp List.minOn_mem

theorem choose_min (ok : possible qs) (price : Assignment → Nat) (path : Realizes r qs vs t) :
    price (choose r qs ok price) ≤ price (vs,t) :=
  List.apply_minOn_le_of_mem (assignments_iff.mpr path)

/-- Number of raw offset extra bits, excluding the FSE codes. -/
def extraPrice (a : Assignment) : Nat := (a.1.map Nat.log2).sum

end RCompress.Zstd
