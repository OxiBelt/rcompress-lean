import RCompress.Algorithms.PassRows

namespace RCompress.Deflate.Screen.Residual.Rows
open LZ

inductive Kind where
  | low
  | high
  | matchCode
  deriving Repr, DecidableEq, BEq

def kind : Token → Kind
  | .lit b => if b.toNat < 144 then .low else .high
  | .copy .. => .matchCode

def source : Kind → Token
  | .low => .lit 0
  | .high => .lit 255
  | .matchCode => .copy 1 3

theorem reward (t : Token) : fee false (source (kind t)) = fee false t := by
  cases t with
  | copy => simp [kind,source,fee]
  | lit x =>
    have lim := x.toNat_lt
    rw [kind];split
    next lt => simp [lt,source,fee,symbolWidth]
    next ge => simp [lim,ge,source,fee,symbolWidth]

def next (r : Row) (k : Kind) : Row := label ((view r).add (source k)) (move (reach r).1 _)

theorem advance (s : Meter) (ok : Form s) (t : Token) :
    next (label s ok) (kind t) = label (s.add t) (move ok t) := by
  have rel : CountEq ((view (label s ok)).add (source (kind t))) (s.add t) := by
    intro ts
    have same := represented ok (source (kind t)::ts)
    change weight (consume ((view (label s ok)).add (source (kind t))) ts) =
      weight (consume (s.add (source (kind t))) ts) at same
    rw [same,joined (move ok _).small,joined (move ok _).small]
    have simple (m : Meter) : weight m =
        if m.n ≤ 9 ∧ m.sum ≤ 88 then 8 else min 8 (88-m.sum) := by
      unfold weight Stopping;split <;> simp_all
    simp only [simple,Meter.add,reward]
  exact Fin.ext ((criterion (move (reach _).1 _) (move ok t)).mpr rel)

def weightAt (r : Row) := weight (view r)

theorem final {s : Meter} (ok : Form s) : weightAt (label s ok) = weight s :=
  represented ok []

end RCompress.Deflate.Screen.Residual.Rows
