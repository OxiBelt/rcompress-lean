import RCompress.Formats.Container.TileDoubling

namespace RCompress.Container.Tiles.Density.Row

def below (x : Row) (e n : Nat) := ∀ k, x.value k * 2^e ≤ count (n+k)
def above (x : Row) (e n : Nat) := ∀ k, count (n+k) ≤ x.value k * 2^e

theorem mono (x : Row) {f g : Nat → Nat} (le : ∀ k, f k ≤ g k) (k : Nat) :
    x.eval f k ≤ x.eval g k := by
  simp only [eval]
  repeat' first | apply Nat.add_le_add | apply Nat.mul_le_mul_left | apply le

theorem hom (x : Row) (f : Nat → Nat) (k t : Nat) :
    x.eval (fun i => f i * t) k = x.eval f k * t := by
  simp only [eval,Nat.add_mul,Nat.mul_assoc]

theorem project (x : Row) (n k : Nat) :
    x.eval (fun i => count (n+i)) k = x.value (n+k) := by
  simp only [eval,value,← Nat.add_assoc]

variable {x : Row} {n e : Nat}

theorem sq_lower (h : x.below e n) : (x.join x).below (e+e) (n+n) := by
  intro k
  rw [composition,Nat.pow_add,← Nat.mul_assoc,← hom,Nat.add_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (mono x h k)) ?_
  rw [project]
  exact h _

theorem sq_upper (h : x.above e n) : (x.join x).above (e+e) (n+n) := by
  intro k
  rw [composition,Nat.pow_add,← Nat.mul_assoc,← hom,Nat.add_assoc]
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ (mono x h k))
  rw [project]
  exact h _

theorem advance_lower (h : x.below e n) (b : Bool) :
    (x.digit b).below (e+e) (n+n+b.toNat) := by
  cases b
  · exact sq_lower h
  · intro k
    change (x.join x).step.value k * _ ≤ _
    rw [next,show n+n+true.toNat+k = n+n+(k+1) by simp;omega]
    exact sq_lower h _

theorem advance_upper (h : x.above e n) (b : Bool) :
    (x.digit b).above (e+e) (n+n+b.toNat) := by
  cases b
  · exact sq_upper h
  · intro k
    change _ ≤ (x.join x).step.value k * _
    rw [next,show n+n+true.toNat+k = n+n+(k+1) by simp;omega]
    exact sq_upper h _

end RCompress.Container.Tiles.Density.Row

namespace RCompress.Container.Tiles.Density.Row

def ceil (a t : Nat) := (a+2^t-1)/2^t

def down (x : Row) (t : Nat) := Row.mk (x.a/2^t) (x.b/2^t) (x.c/2^t) (x.d/2^t)
def up (x : Row) (t : Nat) := Row.mk (ceil x.a t) (ceil x.b t) (ceil x.c t) (ceil x.d t)

theorem rounds (a t : Nat) : a ≤ ceil a t * 2^t ∧ ceil a t * 2^t < a+2^t := by
  have h := Nat.two_pow_pos t
  have lower := Nat.lt_mul_div_succ (a+2^t-1) h
  rw [Nat.mul_comm,Nat.add_mul,Nat.one_mul] at lower
  have upper := Nat.div_mul_le_self (a+2^t-1) (2^t)
  unfold ceil
  omega

theorem down_eq (x : Row) (t k : Nat) :
    (x.down t).value k * 2^t ≤ x.value k := by
  simp only [value,eval,down,Nat.add_mul]
  repeat' first | apply Nat.add_le_add | rw [Nat.mul_right_comm _ (count _)]
                 | apply Nat.mul_le_mul_right | apply Nat.div_mul_le_self

theorem up_eq (x : Row) (t k : Nat) :
    x.value k ≤ (x.up t).value k * 2^t := by
  simp only [value,eval,up,Nat.add_mul]
  repeat' first | apply Nat.add_le_add | rw [Nat.mul_right_comm _ (count _)]
                 | apply Nat.mul_le_mul_right | exact (rounds _ _).1

theorem shrink {x : Row} {n e : Nat} (h : x.below e n) (t : Nat) :
    (x.down t).below (t+e) n := by
  intro k
  rw [Nat.pow_add,← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (down_eq _ _ _)) (h k)

theorem expand {x : Row} {n e : Nat} (h : x.above e n) (t : Nat) :
    (x.up t).above (t+e) n := by
  intro k
  rw [Nat.pow_add,← Nat.mul_assoc]
  exact Nat.le_trans (h k) (Nat.mul_le_mul_right _ (up_eq _ _ _))

end RCompress.Container.Tiles.Density.Row

namespace RCompress.Container.Tiles.Density

def trim (p s : Nat) := s.log2+1-p

theorem limit (x : Row) (p : Nat) : (x.up (trim p x.total)).total < 2^p+4 := by
  let t := trim p x.total
  have small : x.total < 2^p * 2^t := by
    rw [← Nat.pow_add]
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (by unfold t trim;omega))
  have a := (Row.rounds x.a t).2
  have b := (Row.rounds x.b t).2
  have c := (Row.rounds x.c t).2
  have d := (Row.rounds x.d t).2
  apply Nat.lt_of_mul_lt_mul_right (a := 2^t)
  simp only [Row.up,Row.total,Nat.add_mul] at small ⊢
  change (Row.ceil x.a t * 2^t + Row.ceil x.b t * 2^t + Row.ceil x.c t * 2^t +
    Row.ceil x.d t * 2^t) < 2^p * 2^t + 4 * 2^t
  omega

structure Interval where
  low : Row
  high : Row
  exponent : Nat
  deriving Repr, BEq

namespace Interval

def start : Interval := ⟨.one,.one,0⟩

def push (p : Nat) (x : Interval) (b : Bool) :=
  let lo := x.low.digit b
  let hi := x.high.digit b
  let t := trim p hi.total
  Interval.mk (lo.down t) (hi.up t) (t+(x.exponent+x.exponent))

structure Sound (p : Nat) (x : Interval) (n : Nat) : Prop where
  lo : x.low.below x.exponent n
  hi : x.high.above x.exponent n
  cap : x.high.total < 2^p+4

theorem step (p : Nat) (x : Interval) (n : Nat) (b : Bool) (ok : Sound p x n) :
    Sound p (push p x b) (n+n+b.toNat) :=
  ⟨Row.shrink (Row.advance_lower ok.lo b) _,Row.expand (Row.advance_upper ok.hi b) _,
    limit _ p⟩

def atSize (p n : Nat) := (ladder start (push p) n).1

theorem sound (p n : Nat) : Sound p (atSize p n) n := by
  apply invariant start (push p) (Sound p) _ (step p) n
  constructor
  · intro k;simp [start,Row.unit]
  · intro k;simp [start,Row.unit]
  · simp [start,Row.total,Row.one]

theorem endpoints {p n : Nat} {x : Interval} (ok : Sound p x n) :
    x.low.total * 2^x.exponent ≤ count n ∧ count n ≤ x.high.total * 2^x.exponent := by
  rw [Row.total_eq,Row.total_eq]
  exact ⟨ok.lo 0,ok.hi 0⟩

theorem bounded {p n : Nat} {x : Interval} (ok : Sound p x n) :
    x.low.total ≤ x.high.total ∧ x.high.total < 2^p+4 := by
  obtain ⟨lo,hi⟩ := endpoints ok
  exact ⟨Nat.le_of_mul_le_mul_right (Nat.le_trans lo hi) (Nat.two_pow_pos _),ok.cap⟩

end Interval
end RCompress.Container.Tiles.Density

namespace RCompress.Container.Tiles.Density.Row

theorem total_add (x y : Row) : (x.add y).total = x.total+y.total := by
  simp only [total,add]
  omega

theorem total_times (v : Nat) (x : Row) : (times v x).total = v*x.total := by
  simp only [total,times,Nat.mul_add]

theorem total_step (x : Row) : x.step.total ≤ 3*x.total := by
  simp only [total,step]
  omega

theorem product_limit (x : Row) : (x.join x).total ≤ 27*x.total*x.total := by
  have first := total_step x
  have second := total_step x.step
  have third := total_step x.step.step
  rw [join,total_add,total_add,total_add,total_times,total_times,total_times,total_times,
    Nat.mul_comm 27,Nat.mul_assoc]
  conv => rhs;lhs;rw [total]
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
  repeat' first | apply Nat.add_le_add | apply Nat.mul_le_mul_left | omega

theorem digit_limit (x : Row) (b : Bool) : (x.digit b).total ≤ 81*x.total*x.total := by
  have charge := product_limit x
  have shifted := total_step (x.join x)
  rw [Nat.mul_assoc] at charge
  rw [Nat.mul_assoc]
  cases b <;> simp only [digit,↓reduceIte,Bool.false_eq_true] <;> omega

end RCompress.Container.Tiles.Density.Row
