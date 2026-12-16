import RCompress.Formats.Zstd.Reverse.ShortestDemand
import RCompress.Reference.Scalar

namespace RCompress.Zstd.Backward

/-- Forward assignments using the original transition relation. Every
    literal has tag zero and every copy requests its actual distance. -/
inductive Runs : Repeats → Nat → List Tagged → Repeats → Prop where
  | nil (r : Repeats) (l : Nat) : Runs r l [] r
  | lit {r t : Repeats} {l : Nat} {xs : List Tagged} (b : UInt8) :
    Runs r (l+1) xs t → Runs r l ((.lit b,0)::xs) t
  | copy {r s t : Repeats} {l d v : Nat} {xs : List Tagged} (n : Nat) :
    Transition r l v s → s.first = d → Runs s 0 xs t → Runs r l ((.copy d n,v)::xs) t

def run (r : Repeats) (l : Nat) : List Tagged → Option Repeats
  | [] => some r
  | (.lit _,v)::xs => if v = 0 then run r (l+1) xs else none
  | (.copy d _,v)::xs => do
    let s ← Zstd.resolve r l v
    if s.first = d then run s 0 xs else none

variable {r s t : Repeats} {l d n v : Nat} {xs : List Tagged} {b : UInt8}

theorem lit : Runs r l ((.lit b,v)::xs) t ↔ v = 0 ∧ Runs r (l+1) xs t := by
  constructor
  · intro h;cases h;exact ⟨rfl,by assumption⟩
  · rintro ⟨rfl,h⟩;exact .lit b h

theorem copy : Runs r l ((.copy d n,v)::xs) t ↔
    ∃ s, Transition r l v s ∧ s.first = d ∧ Runs s 0 xs t := by
  constructor
  · intro h;cases h;exact ⟨_,by assumption,by assumption,by assumption⟩
  · rintro ⟨s,x,y,z⟩;exact .copy n x y z

theorem exact_run : run r l xs = some t ↔ Runs r l xs t := by
  induction xs generalizing r l with
  | nil =>
    constructor
    · intro h;cases h;exact .nil ..
    · intro h;cases h;rfl
  | cons x xs ih =>
    obtain ⟨tok,v⟩ := x
    cases tok with
    | lit b =>
      simp only [run,lit]
      split <;> simp [*]
    | copy d n =>
      rw [run,copy]
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,resolve_iff]
      apply exists_congr
      intro state
      split <;> simp [*]

theorem exact_domain (r : Repeats) (l : Nat) (xs : List Tagged) :
    (expand (compile xs)).Holds l r ↔ ∃ t, Runs r l xs t := by
  induction xs generalizing l r with
  | nil =>
    exact iff_of_true (Boundary.finish ..) ⟨_,.nil ..⟩
  | cons x xs ih =>
    rw [Backward.unfold]
    obtain ⟨tok,v⟩ := x
    cases tok with
    | lit b => simp only [Boundary.literal,lit,ih,exists_and_left]
    | copy d n =>
      simp only [Boundary.copy,copy,ih]
      constructor
      · rintro ⟨s,a,b,t,h⟩;exact ⟨t,s,a,b,h⟩
      · rintro ⟨t,s,a,b,h⟩;exact ⟨s,a,b,t,h⟩

theorem Runs.positive (path : Runs r l xs t) (ok : r.Positive) : t.Positive := by
  induction path with
  | nil => exact ok
  | lit _ _ ih => exact ih ok
  | copy _ edge _ _ ih => exact ih (edge.positive ok)

theorem exact_check : (expand (compile xs)).Holds l r ↔ (run r l xs).isSome := by
  simp only [exact_domain,Option.isSome_iff_exists,exact_run]

end RCompress.Zstd.Backward
