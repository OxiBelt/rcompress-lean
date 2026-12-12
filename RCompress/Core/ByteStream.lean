import RCompress.Core.Serialization

/-!
Repeated byte grammars to a known end. The cursor consumes the input
in a tail loop with an explicit remaining-byte bound, rejecting an
empty production at a nonempty suffix. No untrusted count is used
to allocate or set the recursion limit.
-/
namespace RCompress.Wire.ByteGrammar

variable {α : Type} {p : ByteGrammar α} {xs : Bytes} {out : List α} {k : Nat}

def Positive (g : ByteGrammar α) := ∀ a u, g.accepts a u → 0 < u.length

def collect (g : ByteGrammar α) (rev : List α) (xs : Bytes) : Nat → Option (List α)
  | 0 => if xs.isEmpty then some rev.reverse else none
  | k+1 =>
    if xs.isEmpty then some rev.reverse
    else do
      let (v,n,tail) ← g.run xs
      if n = 0 then none else collect g (v::rev) tail k

def series (g : ByteGrammar α) (xs : Bytes) := collect g [] xs xs.length

theorem ended (g : ByteGrammar α) (rev : List α) (k : Nat) :
    collect g rev [] k = some rev.reverse := by cases k <;> rfl

theorem collect_sound {rev : List α} (ok : collect p rev xs k = some out) :
    ∃ vs, Sequence p vs xs ∧ out = rev.reverse ++ vs := by
  induction k generalizing rev xs with
  | zero =>
    simp only [collect] at ok
    split at ok
    next e =>
      cases ok
      obtain rfl := List.isEmpty_iff.mp e
      exact ⟨_,.nil,(List.append_nil _).symm⟩
    next => contradiction
  | succ k ih =>
    rw [collect] at ok
    split at ok
    next e =>
      cases ok
      obtain rfl := List.isEmpty_iff.mp e
      exact ⟨_,.nil,(List.append_nil _).symm⟩
    next =>
      obtain ⟨⟨v,n,r⟩,got,sub⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨a,first,_,rfl⟩ := run_iff.mp got
      dsimp only at sub
      split at sub
      next => contradiction
      next =>
        obtain ⟨_,seq,rfl⟩ := ih sub
        exact ⟨_,.cons first seq,by simp⟩

theorem Sequence.complete (h : Sequence p out xs) (pos : Positive p)
    (fuel : xs.length ≤ k) (rev : List α) :
    collect p rev xs k = some (rev.reverse ++ out) := by
  induction h generalizing k rev with
  | nil => simp [ended]
  | @cons a u vs s first more ih =>
    have fresh := pos _ _ first
    rw [List.length_append] at fuel
    cases k with
    | zero => omega
    | succ k =>
      have nz : (u ++ s).isEmpty ≠ true := by
        intro empty
        have e := congrArg List.length (List.isEmpty_iff.mp empty)
        rw [List.length_append,List.length_nil] at e
        omega
      rw [collect,ite_eq_right nz,emit first]
      simp [Nat.ne_of_gt fresh,ih (k := k) (by omega) (a::rev)]

theorem series_iff (pos : Positive p) : series p xs = some out ↔ Sequence p out xs := by
  constructor
  · intro h
    obtain ⟨_,seq,rfl⟩ := collect_sound h
    exact seq
  · intro h
    exact h.complete pos (Nat.le_refl _) []

theorem sequence_bound (pos : Positive p) (h : Sequence p out xs) :
    out.length ≤ xs.length := by simpa using h.minimum (n := 1) pos

/-- Recognize a length-delimited payload by a separate whole-word
    recognizer without sacrificing the prefix consumption theorem. -/
def segment (n : Nat) (relation : α → Bytes → Prop) (recognize : Bytes → Option α)
    (proof : ∀ a bytes, recognize bytes = some a ↔ relation a bytes) : ByteGrammar α where
  accepts a xs := xs.length = n ∧ relation a xs
  run xs := do
    let (word,rest) ← cut n xs
    let a ← recognize word
    return (a,n,rest)
  correct := by
    intro xs x k tail
    constructor
    · intro h
      obtain ⟨⟨a,r⟩,head,more⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v,hit,eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
      obtain ⟨len,rfl⟩ := cut_iff.mp head
      exact ⟨_,⟨len,(proof ..).mp hit⟩,len,rfl⟩
    · rintro ⟨a,⟨rfl,p⟩,rfl,rfl⟩
      have hit := (cut_iff (bs := a ++ tail) (tail := tail)).mpr ⟨rfl,rfl⟩
      simp only [hit,Option.bind_eq_bind,Option.bind_some,(proof ..).mpr p,Option.pure_def]

end RCompress.Wire.ByteGrammar
