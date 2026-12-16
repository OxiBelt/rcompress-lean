import RCompress.Spec.LZ
import RCompress.Formats.Zstd.Reverse.DemandOrder

namespace RCompress.Zstd.Backward
open LZ

structure Boundary where
  fresh : Need
  afterLiteral : Need
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Boundary

def closed : Boundary := ⟨none,none⟩
def free : Boundary := ⟨some Backward.any,some Backward.any⟩
def field (z : Boundary) (n : Nat) : Need := if n = 0 then z.fresh else z.afterLiteral
def Holds (z : Boundary) (n : Nat) (r : Repeats) := accepts (z.field n) r
def live (z : Boundary) := z.fresh.isSome || z.afterLiteral.isSome

instance (z : Boundary) (n : Nat) (r : Repeats) : Decidable (z.Holds n r) :=
  inferInstanceAs (Decidable (accepts _ _))

def prepend (t : Token) (v : Nat) (z : Boundary) : Boundary :=
  match t with
  | .lit _ => if v = 0 then ⟨z.afterLiteral,z.afterLiteral⟩ else closed
  | .copy d _ => ⟨pull 0 d v z.fresh,pull 1 d v z.fresh⟩

variable {z x y : Boundary} {t : Token} {r : Repeats} {n d v k : Nat}

theorem literal {b : UInt8} : (z.prepend (.lit b) v).Holds n r ↔
    v = 0 ∧ z.Holds (n+1) r := by
  by_cases ok : v = 0
  · simp [Holds,prepend,field,ok]
  · simp [Holds,prepend,field,ok,closed,accepts]

theorem copy : (z.prepend (.copy d k) v).Holds n r ↔
    ∃ s, Transition r n v s ∧ s.first = d ∧ z.Holds 0 s := by
  have eq : (z.prepend (.copy d k) v).field n = pull n d v z.fresh := by
    by_cases none : n = 0
    · simp [none,field,prepend]
    · rw [field,ite_eq_right none,prepend]
      exact kind 1 n (by simp [none])
  rw [Holds,eq,iff_step]
  rfl

theorem finish (n : Nat) (r : Repeats) : free.Holds n r := by
  rw [Holds,field];split <;> exact any_ok _

theorem possible : z.live ↔ ∃ n r, z.Holds n r := by
  rw [live,Bool.or_eq_true,← Backward.live,← Backward.live]
  constructor
  · rintro (⟨r,h⟩|⟨r,h⟩)
    · exact ⟨0,r,h⟩
    · exact ⟨1,r,h⟩
  · rintro ⟨n,r,h⟩
    rw [Holds,field] at h
    split at h
    · exact .inl ⟨r,h⟩
    · exact .inr ⟨r,h⟩

def Covers (x y : Boundary) := ∀ n r, y.Holds n r → x.Holds n r

def test (x y : Boundary) :=
  Backward.test x.fresh y.fresh && Backward.test x.afterLiteral y.afterLiteral

theorem exact : test x y ↔ x.Covers y := by
  rw [test,Bool.and_eq_true,Backward.exact,Backward.exact]
  constructor
  · intro h n r
    simp only [Holds,field]
    split
    · exact h.1 r
    · exact h.2 r
  · exact fun h => ⟨h 0,h 1⟩

theorem Covers.step (ok : x.Covers y) (t : Token) (v : Nat) :
    (x.prepend t v).Covers (y.prepend t v) := by
  intro n r hit
  cases t with
  | lit b =>
    have h := literal.mp hit
    exact literal.mpr ⟨h.1,ok _ _ h.2⟩
  | copy d k =>
    obtain ⟨s,move,uses,held⟩ := copy.mp hit
    exact copy.mpr ⟨s,move,uses,ok _ _ held⟩

end Boundary
end RCompress.Zstd.Backward
