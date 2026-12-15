import RCompress.Formats.Container.TileDensity

namespace RCompress.Container.Tiles.Density

/-- Nonnegative coefficients for four neighboring terms of the recurrence. -/
structure Row where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving Repr, BEq

namespace Row

def one : Row := ⟨1,0,0,0⟩
def step (x : Row) : Row := ⟨x.d*2,x.a,x.b,x.c+x.d⟩
def add (x y : Row) : Row := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def times (v : Nat) (x : Row) : Row := ⟨v*x.a,v*x.b,v*x.c,v*x.d⟩

def eval (x : Row) (f : Nat → Nat) (k : Nat) :=
  x.a*f k + x.b*f (k+1) + x.c*f (k+2) + x.d*f (k+3)

def value (x : Row) := x.eval count

def join (x y : Row) :=
  (((times x.a y).add (times x.b y.step)).add (times x.c y.step.step)).add
    (times x.d y.step.step.step)

theorem unit (k : Nat) : one.value k = count k := by simp [value,eval,one]

theorem next (x : Row) (k : Nat) : x.step.value k = x.value (k+1) := by
  simp only [value,eval,step,show k+1+3 = k+4 from rfl,recurrence k,
    Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
  ac_rfl

theorem linear (x y : Row) (k : Nat) :
    (x.add y).value k = x.value k+y.value k := by
  simp only [value,eval,add,Nat.add_mul]
  ac_rfl

theorem scale (v : Nat) (x : Row) (k : Nat) :
    (times v x).value k = v*x.value k := by
  simp only [value,eval,times,Nat.mul_assoc,Nat.mul_add]

theorem composition (x y : Row) (k : Nat) :
    (x.join y).value k = x.eval y.value k := by
  simp only [join,linear,scale,next]
  rfl

end Row
end RCompress.Container.Tiles.Density

namespace RCompress.Container.Tiles.Density

/-- The cost counts calls of the digit transition on the actual execution path. -/
def ladder {α : Type} (start : α) (digit : α → Bool → α) : Nat → α × Nat
  | 0 => (start,0)
  | n+1 =>
    let (smaller,cost) := ladder start digit ((n+1)/2)
    (digit smaller ((n+1)%2 == 1),cost+1)
termination_by n => n
decreasing_by omega

theorem invariant {α : Type} (start : α) (digit : α → Bool → α) (P : α → Nat → Prop)
    (base : P start 0) (step : ∀ x n b, P x n → P (digit x b) (n+n+b.toNat)) (n : Nat) :
    P (ladder start digit n).1 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [ladder];exact base
    | succ n =>
      have h := step _ ((n+1)/2) ((n+1)%2 == 1) (ih _ (by omega))
      have same : (n+1)/2 + (n+1)/2 + (((n+1)%2 == 1).toNat) = n+1 := by
        by_cases h : (n+1)%2 = 1
        · rw [h];simp;omega
        · have e : (n+1)%2 = 0 := by omega
          rw [e];simp;omega
      rw [same] at h
      rw [ladder]
      exact h

theorem cost {α : Type} (start : α) (digit : α → Bool → α) (n : Nat) :
    (ladder start digit n).2 = if n = 0 then 0 else n.log2+1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [ladder];rfl
    | succ n =>
      rw [ladder]
      dsimp only
      rw [ih ((n+1)/2) (by omega),Nat.log2_def (n+1)]
      split <;> simp only [Nat.add_one_ne_zero,↓reduceIte] <;> split <;> omega

namespace Row

def Represents (x : Row) (n : Nat) := ∀ k, x.value k = count (n+k)

theorem sum {x y : Row} {m n : Nat} (xl : x.Represents m) (yl : y.Represents n) :
    (x.join y).Represents (m+n) := by
  intro k
  rw [composition]
  unfold Represents at xl yl
  simp only [eval,yl,← Nat.add_assoc]
  rw [Nat.add_assoc m n k,← xl]
  rfl

def digit (x : Row) (b : Bool) := if b then (x.join x).step else x.join x

theorem doubles (x : Row) (n : Nat) (b : Bool) (ok : x.Represents n) :
    (digit x b).Represents (n+n+b.toNat) := by
  cases b
  · change (x.join x).Represents (n+n)
    exact sum ok ok
  · intro k
    change (x.join x).step.value k = _
    rw [next,sum ok ok,show n+n+(k+1) = n+n+true.toNat+k by simp;omega]

def power (n : Nat) := (ladder one digit n).1

theorem exact (n : Nat) : (power n).Represents n :=
  invariant one digit Represents (by intro k;rw [unit,Nat.zero_add]) doubles n

def total (x : Row) := x.a+x.b+x.c+x.d

theorem total_eq (x : Row) : x.total = x.value 0 := by
  change _ = x.a*1+x.b*1+x.c*1+x.d*1
  simp [total]

theorem count_eq (n : Nat) : (power n).total = count n := by rw [total_eq,exact,Nat.add_zero]

end Row
end RCompress.Container.Tiles.Density
