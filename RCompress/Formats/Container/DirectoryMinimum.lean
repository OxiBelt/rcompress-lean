import RCompress.Formats.Container.EmptySeparation
import RCompress.Core.Numbering

namespace RCompress.Container.Gaps

abbrev Choices (k n : Nat) := {xs : List (Fin k) // xs.length = n}

namespace Choices

variable {k n : Nat}

def join (a : Fin k × Choices k n) : Choices k (n+1) :=
  ⟨a.1::a.2.val,by rw [List.length_cons,a.2.property]⟩

def parts : Choices k (n+1) → Fin k × Choices k n
  | ⟨x::xs,ok⟩ => (x,⟨xs,Nat.succ.inj ok⟩)

def numbering (k : Nat) (pos : 0 < k) : (n : Nat) → Numbering (Choices k n)
  | 0 =>
    { count := 1
      positive := by decide
      rank := fun _ => 0
      unrank := fun _ => ⟨[],rfl⟩
      bound := fun _ => Nat.lt_succ_self _
      decode := by
        rintro ⟨xs,h⟩
        have eq := List.eq_nil_of_length_eq_zero h
        subst xs;rfl
      encode := by intro i h;show 0 = i;omega }
  | n+1 =>
    ((Numbering.numbers k pos).pair (numbering k pos n)).transform join parts
      (by rintro ⟨_|⟨a,as⟩,h⟩;contradiction;rfl)
      (by intro x;cases x;rfl)

theorem count (pos : 0 < k) (n : Nat) : (numbering k pos n).count = k^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (numbering k pos n).count * k = _
    rw [ih,Nat.pow_succ]

end Choices
end RCompress.Container.Gaps

namespace RCompress.Container.Gaps

def Accept (p : Policy) (s : Brotli.Standard) (xs tail : Bytes) :=
  (unpack p s 0 (xs++tail)).isSome

/-- Each saved value is all information about the earlier bytes.
    The receiver knows the family, its parameters and the profile. -/
def Sufficient (p : Policy) (s : Brotli.Standard) (k n limit : Nat) :=
  ∃ (save : Choices k n → Nat) (resume : Nat → Bytes → Bool),
    (∀ v, save v < limit) ∧
      ∀ v tail, resume (save v) tail = Accept p s (data p.profile.convention v.val) tail

variable {k n limit : Nat}

theorem different (p : Policy) (s : Brotli.Standard) (fit : Room k n)
    (a b : Choices k n) :
    Accept p s (data p.profile.convention a.val) (appendix b.val) ↔ a = b := by
  have yes : Room k a.val.length := by rw [a.property];exact fit
  rw [Accept,decision p s yes (a.property.trans b.property.symm)]
  by_cases h : a.val = b.val
  · rw [ite_eq_left h]
    exact iff_of_true rfl (Subtype.ext h)
  · rw [ite_eq_right h]
    exact iff_of_false (by decide) (fun h' => h (congrArg Subtype.val h'))

theorem minimum (p : Policy) (s : Brotli.Standard) (pos : 0 < k) (ok : Room k n) :
    Sufficient p s k n limit ↔ k^n ≤ limit := by
  let code := Choices.numbering k pos n
  rw [← Choices.count pos n]
  constructor
  · rintro ⟨save,resume,size,law⟩
    refine code.minimum save ?_ _ size
    intro a b h
    have eq : Accept p s (data p.profile.convention a.val) (appendix b.val) =
        Accept p s (data p.profile.convention b.val) (appendix b.val) := by
      rw [← law,← law,h]
    exact (different p s ok a b).mp (by rw [eq];exact (different p s ok b b).mpr rfl)
  · intro large
    refine ⟨code.rank,fun i => Accept p s (data p.profile.convention (code.unrank i).val),
      fun v => Nat.lt_of_lt_of_le (code.bound v) large,?_⟩
    intro v tail
    simp only [code.decode]

theorem bits (p : Policy) (s : Brotli.Standard) (r n w : Nat)
    (ok : Room (2^r) n) : Sufficient p s (2^r) n (2^w) ↔ r*n ≤ w := by
  rw [minimum _ _ (Nat.two_pow_pos _) ok,← Nat.pow_mul,Nat.pow_le_pow_iff_right (by decide)]

end RCompress.Container.Gaps

namespace RCompress.Container.Gaps

def BytesOnly (p : Policy) (s : Brotli.Standard) (limit : Nat) :=
  ∃ (save : Bytes → Nat) (resume : Nat → Bytes → Bool),
    (∀ word, save word < limit) ∧
    ∀ word tail, resume (save word) tail = Accept p s word tail

theorem absolute {p : Policy} {s : Brotli.Standard} {w : Nat} (ok : BytesOnly p s (2^w))
    (k n : Nat) (pos : 0 < k) (room : Room k n) : k^n ≤ 2^w := by
  obtain ⟨save,resume,fit,law⟩ := ok
  exact (minimum p s pos room).mp
    ⟨fun x => save (data p.profile.convention x.val),resume,fun _ => fit _,fun _ => law _⟩

theorem blocks {p : Policy} {s : Brotli.Standard} {w : Nat} (ok : BytesOnly p s (2^w))
    {k n r d : Nat} (pos : 0 < k) (room : Room k (d*n)) (rate : 2^r ≤ k^d) :
    r*n ≤ w := by
  have lower := absolute ok _ _ pos room
  rw [Nat.pow_mul] at lower
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_left rate n) lower

def groups := (2^63-6)/(14*64)

theorem ceiling : Room 11 (64*groups) := by
  constructor <;> decide +kernel

theorem large {p : Policy} {s : Brotli.Standard} {w : Nat} (ok : BytesOnly p s (2^w)) :
    221*groups ≤ w :=
  blocks ok (by decide) ceiling (by decide : 2^221 ≤ 11^64)

end RCompress.Container.Gaps
