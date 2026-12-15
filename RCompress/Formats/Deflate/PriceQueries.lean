import RCompress.Formats.Deflate.DPerModel

namespace RCompress.Deflate.Describe.Pulse

structure Bank where
  fixed : Nat := 0
  a : Nat := 0
  b : Nat := 0
  c : Nat := 0
  d : Nat := 0
  e : Nat := 0
  full : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

def Bank.add (x y : Bank) : Bank :=
  ⟨x.fixed+y.fixed,x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e,x.full+y.full⟩

def Bank.eval (x : Bank) (d r : Nat) :=
  x.fixed*d + x.full*cost d r 6 + x.a*cost d r 1 + x.b*cost d r 2 +
  x.c*cost d r 3 + x.d*cost d r 4 + x.e*cost d r 5

def Bank.read (x : Bank) (d r : Nat) :=
  if d = 0 ∧ 0 < x.fixed then none else some (x.eval d r)

def entry (m : Nat) : Bank :=
  if m < 3 then {fixed := m+1} else
  let code := fun i => (decide (m%6 = i)).toNat
  ⟨1,code 1,code 2,code 3,code 4,code 5,m/6⟩

theorem positive (m : Nat) : 0 < (entry m).fixed := by
  unfold entry
  split <;> simp

theorem paid (d r m : Nat) : (entry m).eval d r = d+tail d r m := by
  by_cases small : m < 3
  · simp [entry,small,Bank.eval,tail,Nat.add_mul,Nat.add_comm]
  · have cases : m%6 = 0 ∨ m%6 = 1 ∨ m%6 = 2 ∨ m%6 = 3 ∨ m%6 = 4 ∨ m%6 = 5 := by omega
    have no : cost d r 0 = 0 := by simp [cost]
    rcases cases with h|h|h|h|h|h <;>
      simp [entry,small,Bank.eval,tail,h,no,Nat.add_assoc]

theorem linear (x y : Bank) (d r : Nat) :
    (x.add y).eval d r = x.eval d r + y.eval d r := by
  simp only [Bank.add,Bank.eval,Nat.add_mul];omega

end RCompress.Deflate.Describe.Pulse

namespace RCompress.Deflate.Describe.Pulse
open Joint

def collect : List Batch → Bank
  | [] => {}
  | b::bs => (entry b.more).add (collect bs)

def stats (bs : List Batch) (w : Nat) := collect (group bs w)

theorem summed (x y : Bank) (d r : Nat) :
    (x.add y).read d r = plus (x.read d r) (y.read d r) := by
  by_cases live : d = 0
  · by_cases l : 0 < x.fixed
    · have pos : 0 < (x.add y).fixed := by rw [Bank.add];dsimp;omega
      simp [Bank.read,plus,live,l,pos]
    · by_cases h : 0 < y.fixed
      · have pos : 0 < (x.add y).fixed := by rw [Bank.add];dsimp;omega
        simp [Bank.read,plus,live,l,h,pos]
      · have pos : ¬0 < (x.add y).fixed := by rw [Bank.add];dsimp;omega
        simp [Bank.read,plus,live,l,h,pos,linear]
  · simp [Bank.read,plus,live,linear]

theorem price_eq (p : Prices) (bs : List Batch) {w : Nat} (live : 0 < w) (range : w < 16)
    (only : ∀ x ∈ bs, x.value = w) :
    total p bs = (collect bs).read (p w) (p 16) := by
  induction bs with
  | nil => simp [total_nil,collect,Bank.read,Bank.eval]
  | cons x bs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp only
    rw [total_cons,collect,summed,ih rest,show x = Batch.mk w x.more by rw [← first],
      equivalent live range]
    simp [Bank.read,positive,price,paid]

theorem quote (p : Prices) (bs : List Batch) {w : Nat} (live : 0 < w) (range : w < 16) :
    total p (group bs w) = (stats bs w).read (p w) (p 16) :=
  price_eq p _ live range (fun _ mem => beq_iff_eq.mp (List.mem_filter.mp mem).2)

theorem lookup (bs : List Batch) {w : Nat} (live : 0 < w) (range : w < 16) (r d : Nat) :
    rates bs r w d = (stats bs w).read d r := by
  have other : w ≠ 16 := by omega
  rw [rates,quote _ _ live range]
  simp [model,other]

end RCompress.Deflate.Describe.Pulse

namespace RCompress.Deflate.Describe.Pulse

def probes := [(1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(4,1)]

def same (x y : Bank) :=
  ∀ t ∈ probes, x.read t.1 t.2 = y.read t.1 t.2

theorem unique {x y : Bank} (eq : same x y) : x = y := by
  have a := eq (1,1) (by decide)
  have b := eq (1,2) (by decide)
  have c := eq (1,3) (by decide)
  have d := eq (1,4) (by decide)
  have e := eq (2,1) (by decide)
  have f := eq (2,2) (by decide)
  have g := eq (4,1) (by decide)
  simp [Bank.read,Bank.eval,cost] at a b c d e f g
  have six : x.full = y.full := by omega
  have five : x.e = y.e := by omega
  have four : x.d = y.d := by omega
  have three : x.c = y.c := by omega
  have two : x.b = y.b := by omega
  have one : x.a = y.a := by omega
  have zero : x.fixed = y.fixed := by omega
  cases x;cases y;congr

theorem iff_equal {x y : Bank} :
    same x y ↔ ∀ d r, x.read d r = y.read d r := by
  constructor
  · intro eq;rw [unique eq];intros;rfl
  · exact fun all t _ => all _ _

end RCompress.Deflate.Describe.Pulse

namespace RCompress.Deflate.Describe.Pulse
open Joint

variable {a b : List Batch} {w : Nat}

theorem test (lo : 0 < w) (hi : w < 16) :
    (∀ t ∈ probes, rates a t.2 w t.1 = rates b t.2 w t.1) ↔ stats a w = stats b w := by
  constructor
  · intro eq
    apply unique
    intro t mem
    rw [← lookup a lo hi,← lookup b lo hi]
    exact eq _ mem
  · intro key t _
    rw [lookup a lo hi,lookup b lo hi,key]

theorem all (lo : 0 < w) (hi : w < 16) :
    stats a w = stats b w ↔ ∀ p, total p (group a w) = total p (group b w) := by
  constructor
  · intro eq p;rw [quote _ _ lo hi,quote _ _ lo hi,eq]
  · intro same
    exact (test lo hi).mp (fun t _ => same (model t.2 w t.1))

theorem occupied (bs : List Batch) :
    1 ≤ (collect bs).fixed ↔ bs ≠ [] := by
  cases bs with
  | nil => simp [collect]
  | cons b bs =>
    exact iff_of_true (Nat.le_trans (positive _) (Nat.le_add_right ..)) (by simp)

theorem examples :
    collect [⟨8,0⟩,⟨8,1⟩] = collect [⟨8,2⟩] ∧
      collect [⟨8,3⟩,⟨8,15⟩] = collect [⟨8,9⟩,⟨8,9⟩] := by
  decide +kernel

end RCompress.Deflate.Describe.Pulse
