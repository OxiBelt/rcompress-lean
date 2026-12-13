import RCompress.Formats.Zlib.Continuation

namespace RCompress.Zlib.Opening.Direct
open Wire

variable {id : Bytes}

def Equivalent (p : Scanner Phase Settings) (a b : Phase) :=
  ∀ xs, p.fromState (.need a) xs = p.fromState (.need b) xs

theorem disjoint (size : id.length = 4) (a b : Phase)
    (same : Equivalent (reader (some id)) a b) : a = b := by
  have left := completed size a
  have right := completed size b
  rw [same] at left
  rw [← same] at right
  have miss (t : UInt8) :
      (reader (some id)).fromState (.need .first) [t] = none := by
    change (reader (some id)).fromState (cmf t) [] = none
    rw [cmf];split <;> rfl
  cases a <;> cases b
  · rfl
  · cases ((miss _).symm.trans right)
  · exact False.elim (no_bare size left)
  · cases ((miss _).symm.trans left)
  · exact congrArg Phase.flags (exponent (some id) _ right)
  · exact False.elim (no_bare size left)
  · exact False.elim (no_bare size right)
  · exact False.elim (no_bare size right)
  next e i f j =>
    obtain ⟨values,seq⟩ := (readsID size).mp left
    have eq : e = f := congrArg Settings.exponent values
    have len := congrArg List.length seq
    simp only [continuation,List.length_append,List.length_nil,List.length_drop,size] at len
    have : i = j := Fin.ext (by have := i.isLt;have := j.isLt;omega)
    rw [eq,this]

theorem distinguish (size : id.length = 4) :
    Witnesses (reader (some id)).read (prior id) := by
  have atState (a : Phase) (tail : Bytes) :
      (reader (some id)).read (prior id a ++ tail) =
        (reader (some id)).fromState (.need a) tail := by
    rw [Scanner.read,Scanner.continuation,reaches size];rfl
  constructor
  · intro i
    rw [Scanner.read,Scanner.fromState,reaches size];rfl
  · intro i
    exact ⟨_,_,(atState i _).trans (completed size i)⟩
  · intro i j eq
    apply disjoint size
    intro xs
    rw [← atState,← atState,eq]

def representation : Option (Fin 8 ⊕ (Fin 8 × Fin 4)) → Phase
  | none => .first
  | some (.inl x) => .flags x
  | some (.inr (x,j)) => .identifier x j

def parts : Phase → Option (Fin 8 ⊕ (Fin 8 × Fin 4))
  | .first => none
  | .flags x => some (.inl x)
  | .identifier x j => some (.inr (x,j))

def numbering : Numbering Phase :=
  let exp := Numbering.numbers 8 (by decide)
  let field := Numbering.numbers 4 (by decide)
  (exp.choice (exp.pair field)).optional.transform representation parts
    (by intro s;cases s <;> rfl)
    (by rintro (_|⟨_⟩|⟨_,_⟩) <;> rfl)

theorem number : numbering.count = 41 := rfl

theorem sufficient (s : Phase) : numbering.rank s < 2^6 :=
  Nat.lt_of_lt_of_le (numbering.bound s) (by rw [number];decide)

/-- Lower bound for *any* scanner with the specified settings and
    suffix interface in a fixed environment supplying a dictionary. -/
theorem necessary {σ : Type} (d : Bytes) (p : Scanner σ Settings)
    (sameRead : p.read = (Opening.scanner (some d)).read)
    (n : Nat) (code : σ → Nat) (inj : ∀ x y, code x = code y → x = y) (fits : ∀ x, code x < n) :
    41 ≤ n := by
  rw [← number]
  apply (distinguish (id := big 4 (Adler.checksum d)) (by simp)).minimum numbering p _ n code inj fits
  exact sameRead.trans (same (some d)).symm

end RCompress.Zlib.Opening.Direct
