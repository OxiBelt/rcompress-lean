import RCompress.Formats.Brotli.Scalars.AliasCardinality

namespace RCompress.Brotli.Scalars

/-- A successful query returns an arithmetic progression without
    allocating any of its entries. -/
def inferShift (every : Bool) (xs ys : Bytes) : Option Span :=
  let m := period every xs
  let d := difference every xs ys
  if normal every xs = normal every ys ∧ Allowed m d then some (interval m d) else none

def expand : Option Span → List Nat
  | none => []
  | some s => s.values

theorem solved {every : Bool} {xs ys : Bytes} {s : Span} :
    inferShift every xs ys = some s ↔
      normal every xs = normal every ys ∧ Allowed (period every xs) (difference every xs ys) ∧
        s = interval (period every xs) (difference every xs ys) := by
  simp only [inferShift]
  split
  next h => simp [h.1,h.2,eq_comm]
  next h =>
    constructor
    · intro eq;contradiction
    · rintro ⟨x,y,_⟩;exact (h ⟨x,y⟩).elim

theorem less (every : Bool) (xs ys : Bytes) :
    difference every xs ys < period every xs :=
  Nat.mod_lt _ (positive (pivot every xs))

theorem membership (every : Bool) (xs ys : Bytes) (p : Parameter) :
    p.val ∈ expand (inferShift every xs ys) ↔ applyUnits (.shift p.val) every xs = ys := by
  have valid : Supported (period every xs) := options (pivot every xs)
  rw [wireMatch,parameter valid (less every xs ys)]
  unfold inferShift
  dsimp only
  split
  next ok =>
    rw [expand,indices valid (less every xs ys),and_iff_right p.isLt,and_iff_right ok.1,and_iff_right ok.2]
  next no =>
    exact ⟨fun hit => by contradiction,fun h => (no ⟨h.1,h.2.1⟩).elim⟩

theorem safe {every : Bool} {xs ys : Bytes} {i : Nat}
    (h : i ∈ expand (inferShift every xs ys)) : i < 65536 := by
  cases found : inferShift every xs ys with
  | none => rw [found] at h;contradiction
  | some s =>
    rw [found,expand,(solved.mp found).2.2] at h
    exact ((indices (options _) (less every xs ys)).mp h).1

theorem nonempty {every : Bool} {xs ys : Bytes} {s : Span}
    (hit : inferShift every xs ys = some s) : 0 < s.count ∧ s.start ∈ s.values := by
  rw [(solved.mp hit).2.2]
  have small := less every xs ys
  have start := start_lt small
  have cap : stride (period every xs) ≤ 65536 := Nat.min_le_right _ _
  have pos := (sizes (options (pivot every xs))).1
  have h := (Nat.le_div_iff_mul_le pos).mpr (by simpa using cap :
    1*stride (period every xs) ≤ 65536)
  exact ⟨h,(indices (options _) small).mpr ⟨by dsimp [interval];omega,Nat.mod_eq_of_lt start⟩⟩

end RCompress.Brotli.Scalars
