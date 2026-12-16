import RCompress.Formats.Brotli.Scalars.ScanCost

namespace RCompress.Brotli.Scalars

namespace Mask

def toSpan (a : Mask) : Option Span :=
  if a = reject then none else some ⟨a.key,a.step,65536/a.step⟩

theorem layout {a : Mask} (ok : a ≠ reject) :
    a.toSpan = some (interval a.step a.key) := by
  rw [toSpan,ite_eq_right ok,interval,stride,Nat.min_eq_left (width a),
    Nat.mod_eq_of_lt (representable a)]

theorem representsIndex (a : Mask) (i : Nat) :
    i ∈ expand a.toSpan ↔ ∃ p : Parameter, p.val = i ∧ a.Allows p := by
  by_cases bad : a = reject
  · subst a;simp [toSpan,expand,bottom]
  have m := live bad
  rw [layout bad,expand,indices m.2 m.1,stride,Nat.min_eq_left (width a),
    Nat.mod_eq_of_lt (representable a)]
  constructor
  · rintro ⟨lim,hit⟩
    exact ⟨⟨i,lim⟩,rfl,bad,hit⟩
  · rintro ⟨p,rfl,_,hit⟩
    exact ⟨p.isLt,hit⟩

theorem same (every : Bool) (xs ys : Bytes) :
    (scan every any xs ys).toSpan = inferShift every xs ys := by
  have eq : scan every any xs ys =
      if normal every xs = normal every ys then
        select (period every xs) (difference every xs ys) else reject := by
    apply ext
    intro p
    rw [scanExact,wire,wireMatch]
    split
    next yes => rw [selected (show Supported (period every xs) from options _) (less every xs ys),and_iff_right yes]
    next no => simp [no,bottom]
  rw [eq]
  have lo := less every xs ys
  have ok : Supported (period every xs) := options _
  generalize k : period every xs = m at *
  generalize d : difference every xs ys = n at *
  simp only [inferShift,k,d,select]
  by_cases same : normal every xs = normal every ys
  · by_cases act : Allowed m n
    · simp only [same,act,↓reduceIte,true_and]
      simp [Supported] at ok
      rcases ok with rfl|rfl|rfl|rfl|rfl <;>
        simp [toSpan,key,step,interval,stride] <;> omega
    · simp [same,act,toSpan]
  · simp [same,toSpan]

theorem oracleExact (every : Bool) (xs ys : Bytes) :
    expand (scan every any xs ys).toSpan = brute every xs ys := by rw [same,oracle]

end Mask

end RCompress.Brotli.Scalars
