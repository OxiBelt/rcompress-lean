import RCompress.Formats.Deflate.Runs

namespace RCompress.Deflate.Dynamic
open Wire

inductive Widths (a : Alphabet) : Option Nat → List Nat → Bits → Prop where
  | done (prev) : Widths a prev [] []
  | step {prev w n xs code rest} :
    RunSpec a prev w n code → Widths a (some w) xs rest →
    Widths a prev (List.replicate n w ++ xs) (code ++ rest)

def readWidths (a : Alphabet) (prev : Option Nat) (n : Nat) (bs : Bits) :
    Option (List Nat × Bits) := do
  if n = 0 then some ([],bs) else
    let (r,tail) ← readRun a prev bs
    if r.count ≤ n then
      let v := r.value prev
      let (xs,rest) ← readWidths a (some v) (n - r.count) tail
      return (List.replicate r.count v ++ xs,rest)
    else none
termination_by n
decreasing_by have := Run.positive r; omega

variable {a : Alphabet} {prev : Option Nat} {n : Nat} {xs : List Nat} {bs rest : Bits}

theorem widths_sound {prev : Option Nat} {n : Nat} {xs : List Nat} {bs : Bits} (ok : readWidths a prev n bs = some (xs,rest)) :
    xs.length = n ∧ ∃ bits, Widths a prev xs bits ∧ bs = bits ++ rest := by
  induction n using Nat.strongRecOn generalizing prev bs xs with
  | ind n ih =>
    rw [readWidths] at ok
    split at ok
    next zero => subst n; cases ok; exact ⟨rfl,_,.done _,rfl⟩
    next nonzero =>
      obtain ⟨⟨r,tail⟩,head,more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨valid,rfl⟩ := readRun_iff.mp head
      dsimp only at more
      split at more
      next le =>
        obtain ⟨⟨ys,endBits⟩,run,done⟩ := Option.bind_eq_some_iff.mp more
        cases done
        obtain ⟨size,_,spec,rfl⟩ := ih (n-r.count) (by have := r.positive; omega) run
        exact ⟨by simp only [List.length_append,List.length_replicate,size]; omega,
          _,.step (Run.spec valid) spec,(List.append_assoc ..).symm⟩
      next => contradiction

theorem Widths.read (spec : Widths a prev xs bs) (rest : Bits) :
    readWidths a prev xs.length (bs ++ rest) = some (xs,rest) := by
  induction spec with
  | done => rw [readWidths]; rfl
  | @step prev w n ys code tail first _ ih =>
    obtain ⟨r,valid,rfl,rfl,rfl⟩ := first.fields
    have read := (readRun_iff (bs := r.bits a ++ (tail ++ rest)) (rest := tail ++ rest)).mpr
      ⟨valid,rfl⟩
    have := r.positive
    rw [List.length_append,List.length_replicate,List.append_assoc,readWidths]
    simp only [show r.count + ys.length ≠ 0 by omega,↓reduceIte,read,Option.bind_eq_bind,
      Option.bind_some,Nat.le_add_right,Nat.add_sub_cancel_left,ih,Option.pure_def]

theorem widths_iff : readWidths a prev n bs = some (xs,rest) ↔
    xs.length = n ∧ ∃ bits, Widths a prev xs bits ∧ bs = bits ++ rest := by
  constructor
  · exact widths_sound
  · rintro ⟨rfl,_,s,rfl⟩
    exact s.read _

theorem Widths.cost_bound (spec : Widths a prev xs bs) : xs.length ≤ 138 * bs.length := by
  induction spec with
  | done => simp
  | step first _ ih =>
    obtain ⟨r,valid,rfl,rfl,rfl⟩ := first.fields
    have := Run.max valid
    have := a.progress valid.1
    simp only [List.length_append,List.length_replicate,Run.bits]
    omega

/-- Encode each width independently. This is also the no-repeat baseline
    for measuring header optimization. -/
def directBits (a : Alphabet) (xs : List Nat) := xs.flatMap a.word

theorem direct_spec (a : Alphabet) (prev : Option Nat)
    (ok : ∀ w ∈ xs, w < 16 ∧ a.active w) : Widths a prev xs (directBits a xs) := by
  induction xs generalizing prev with
  | nil => exact .done _
  | cons w ws ih =>
    obtain ⟨lt,active⟩ := ok w (by simp)
    have first := RunSpec.direct (a := a) (prev := prev) lt (a.encoding.mpr ⟨active,rfl⟩)
    exact .step first (ih _ fun x hx => ok _ (List.mem_cons_of_mem _ hx))

end RCompress.Deflate.Dynamic
