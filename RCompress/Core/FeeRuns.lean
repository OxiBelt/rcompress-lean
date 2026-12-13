import Init

namespace RCompress.RMQ

structure Run where
  price : Nat
  more : Nat
  deriving Repr, BEq, Inhabited

def extend (price : Nat) (tail : List Run) : Run :=
  match tail with
  | [] => ⟨price,0⟩
  | r::_ => ⟨price,if r.price = price then r.more+1 else 0⟩

def intervals (fee : Nat → Nat) (i : Nat) : Nat → List Run
  | 0 => []
  | n+1 =>
    let tail := intervals fee (i+1) n
    extend (fee i) tail :: tail

structure Uniform (fee : Nat → Nat) (i stop : Nat) (r : Run) : Prop where
  fits : i+r.more < stop
  flat : ∀ j, i ≤ j → j ≤ i+r.more → fee j = r.price
  maximal : i+r.more+1 < stop → fee (i+r.more+1) ≠ r.price

variable {fee : Nat → Nat} {i n j : Nat} {r : Run}

theorem tip (fee : Nat → Nat) (i n : Nat) :
    Uniform fee i (i+(n+1)) (extend (fee i) (intervals fee (i+1) n)) := by
  induction n generalizing i with
  | zero => exact ⟨by simp [intervals,extend],fun j l h => by
      simp only [extend,intervals] at *;rw [show j = i by omega],by simp [extend,intervals]⟩
  | succ n ih =>
    let x := extend (fee (i+1)) (intervals fee (i+1+1) n)
    have ok : Uniform fee (i+1) (i+1+(n+1)) x := ih (i+1)
    have here := ok.flat (i+1) (Nat.le_refl _) (by omega)
    have bound := ok.fits
    change Uniform _ i _ (extend _ (x :: _))
    rw [extend]
    by_cases eq : x.price = fee i
    · rw [ite_eq_left eq]
      refine ⟨by dsimp;omega,?_,?_⟩
      · intro k l h
        by_cases self : k = i
        · subst k;rfl
        exact (ok.flat k (by omega) (by dsimp at h;omega)).trans eq
      · dsimp
        rw [show i+(x.more+1) = i+1+x.more by omega,← eq]
        exact fun lt => ok.maximal (by omega)
    · rw [ite_eq_right eq]
      refine ⟨by dsimp;omega,?_,?_⟩
      · intro k l h
        have : k = i := by dsimp at h;omega
        subst k;rfl
      · dsimp;exact fun _ => here.symm ▸ eq

theorem length (fee : Nat → Nat) (i n : Nat) : (intervals fee i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [intervals,List.length_cons,ih]

theorem uniform (ok : (intervals fee i n)[j]? = some r) : Uniform fee (i+j) (i+n) r := by
  induction n generalizing i j with
  | zero => simp [intervals] at ok
  | succ n ih =>
    rw [intervals] at ok
    cases j with
    | zero =>
      rw [List.getElem?_cons_zero] at ok
      cases ok;exact tip fee i n
    | succ j =>
      rw [List.getElem?_cons_succ] at ok
      have h := ih ok
      rwa [show i+1+j = i+(j+1) by omega,show i+1+n = i+(n+1) by omega] at h

def build (fee : Nat → Nat) (limit : Nat) := (intervals fee 0 (limit+1)).toArray

def read (table : Array Run) (i : Nat) := table[i]?.getD default

theorem read_ok (fee : Nat → Nat) (limit i : Nat) (inside : i ≤ limit) :
    Uniform fee i (limit+1) (read (build fee limit) i) := by
  have lt : i < (intervals fee 0 (limit+1)).length := by rw [length];omega
  have eq := List.getElem?_eq_getElem lt
  rw [read,build,List.getElem?_toArray,eq]
  simpa using uniform eq

end RCompress.RMQ
