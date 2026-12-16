import RCompress.Formats.Brotli.Scalars.ShortestUndo

namespace RCompress.Brotli.Scalars

structure Summary where
  key : Bytes
  width : Nat
  origin : Nat
  deriving Repr, DecidableEq, BEq

/-- Group once and retain the normalized key plus its modulus and
    original payload. A descriptor is specific to one action mode. -/
def prepare (every : Bool) (xs : Bytes) : Summary :=
  let ps := groups xs
  let u := image (widest (focus every ps))
  let k := u.shape.modulus
  ⟨(act every (k-u.value) ps).flatten,k,u.value⟩

def Summary.find (src dst : Summary) : Option Span :=
  let d := (dst.origin+src.width-src.origin)%src.width
  if src.key = dst.key ∧ Allowed src.width d then some (interval src.width d) else none

theorem compact (every : Bool) (xs : Bytes) :
    prepare every xs = ⟨normal every xs,period every xs,phase every xs⟩ := rfl

theorem query (every : Bool) (xs ys : Bytes) :
    (prepare every xs).find (prepare every ys) = inferShift every xs ys := rfl

theorem sameKey (every : Bool) (xs ys : Bytes) :
    (prepare every xs).key = (prepare every ys).key ↔ ∃ n, applyShift every n xs = ys :=
  (candidate every xs ys).symm

theorem actLength (every : Bool) (n : Nat) (ps : List Bytes) :
    (act every n ps).flatten.length = ps.flatten.length := by
  cases every with
  | false =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      simp [act,extent]
  | true =>
    rw [mapAll]
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rw [List.map_cons,List.flatten_cons,List.flatten_cons,List.length_append,
        List.length_append,extent,ih]

theorem keySize (every : Bool) (xs : Bytes) :
    (prepare every xs).key.length = xs.length := by
  rw [compact]
  simp only [normal,applyShift,actLength,(splitCorrect xs).2]

theorem keyCost (every : Bool) (xs : Bytes) :
    (prepare every xs).key.length = xs.length ∧
    (prepare every xs).origin < 2^21 ∧
    (prepare every xs).width ∈ ([1,128,2048,65536,2097152] : List Nat) := by
  have cap := phaseBound every xs
  have hi : period every xs ≤ 2097152 := Nat.le_of_dvd (by decide) (divides _)
  exact ⟨keySize ..,Nat.lt_of_lt_of_le cap hi,options _⟩

end RCompress.Brotli.Scalars
