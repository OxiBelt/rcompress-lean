import RCompress.Algorithms.Waves.RestrictedTariff
import RCompress.Algorithms.Waves.LabelExpansion

namespace RCompress.LZ.Wave.Joint.Gate
variable {σ τ : Type} (g : Tariff σ τ) (allow : Token → Bool)

def test (allow : Token → Bool) (x : Row σ τ) := x.tokens.all allow

def thin (allow : Token → Bool) (read : Lookup σ τ) : Lookup σ τ :=
  fun i => (read i).filter (test allow)

theorem one (w cap : Nat) (t : Token) (y : Row σ τ) :
    (((g.restrict allow).offers t y.code.state).map (Row.prepend w cap t y)) =
    (if allow t then (g.offers t y.code.state).map (Row.prepend w cap t y) else []) := by
  cases h : allow t <;> simp [Tariff.restrict,h]

theorem many (w cap : Nat) (t : Token) (xs : List (Row σ τ)) :
    ((xs.filter (test allow)).flatMap (fun y =>
      ((g.restrict allow).offers t y.code.state).map (Row.prepend w cap t y))) =
    (xs.flatMap (fun y =>
      (g.offers t y.code.state).map (Row.prepend w cap t y))).filter (test allow) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [List.filter_cons,List.flatMap_cons,List.filter_append]
    have first :
        ((g.offers t y.code.state).map (Row.prepend w cap t y)).filter (test allow) =
        if allow t && test allow y then (g.offers t y.code.state).map (Row.prepend w cap t y)
        else [] := by
      rw [List.filter_map]
      cases a : allow t <;> cases b : test allow y <;>
        unfold test at b <;> simp [Function.comp_def,test,Row.prepend,a,b]
      rw [List.filter_eq_self.mpr (fun _ _ => rfl)]
    rw [first]
    split
    next valid => rw [List.flatMap_cons,one,ih];simp [valid]
    next invalid => simp [invalid,ih]

theorem expand_eq (a : Graph) (w cap i : Nat) (read : Lookup σ τ) :
    expand (g.restrict allow) a w cap i (thin allow read) =
      (expand g a w cap i read).filter (test allow) := by
  rw [expand,expand,List.filter_flatMap]
  apply congrArg ((a.edges i).flatMap ·)
  funext t
  rw [proposals,proposals]
  split
  · exact many ..
  · rfl

end RCompress.LZ.Wave.Joint.Gate
