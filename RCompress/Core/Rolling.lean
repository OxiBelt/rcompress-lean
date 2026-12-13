import RCompress.Core.MinGroup

namespace RCompress.RMQ

/-- Number of positions readable ahead of the current Bellman row. -/
structure Plan where
  group : Nat
  positive : 0 < group
  horizon : Nat

namespace Plan
variable {p : Plan} {i j : Nat}

def slots (p : Plan) := p.horizon / p.group + 1
def key (p : Plan) (i : Nat) := (i / p.group) % p.slots
def aligned (p : Plan) (i : Nat) := i % p.group = 0
def more (p : Plan) (i : Nat) := p.group - 1 - i % p.group

instance (p : Plan) (i : Nat) : Decidable (p.aligned i) := by unfold aligned;infer_instance

theorem room (p : Plan) (i : Nat) : p.key i < p.slots := Nat.mod_lt _ (Nat.succ_pos _)

theorem base (a : p.aligned i) : p.group * (i/p.group) = i := by
  have := Nat.div_add_mod i p.group
  rw [aligned] at a;omega

theorem different {n a b : Nat} (lt : a < b) (near : b < a+n) : a%n ≠ b%n := by
  intro eq
  have l := Nat.div_add_mod a n
  have r := Nat.div_add_mod b n
  have hi : a/n < b/n := Nat.lt_of_not_ge (fun h => by have := Nat.mul_le_mul_left n h;omega)
  have := Nat.mul_le_mul_left n hi
  rw [Nat.mul_succ] at this
  omega

theorem apart (a : p.aligned i) (b : p.aligned j) (lt : i < j) (near : j ≤ i+p.horizon) :
    p.key i ≠ p.key j := by
  apply different
  · apply (Nat.div_lt_iff_lt_mul p.positive).mpr
    rw [Nat.mul_comm,base b];exact lt
  · have h : j ≤ p.horizon + p.group * (i/p.group) := by rw [base a];omega
    have d := Nat.div_le_div_right (c := p.group) h
    rw [Nat.add_mul_div_left _ _ p.positive] at d
    unfold slots;omega

theorem whole (a : p.aligned i) : p.more i = p.group-1 := by
  rw [more,a,Nat.sub_zero]

theorem next (room : 0 < p.more i) : p.more i = p.more (i+1)+1 := by
  have h : i%p.group + 1 < p.group := by unfold more at room;omega
  have eq : (i+1)%p.group = i%p.group + 1 := by
    rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega : 1 < p.group),Nat.mod_eq_of_lt h]
  rw [more,more,eq];omega

end Plan

structure Cache where
  carry : Hit
  row : Array Hit

def blank (p : Plan) : Cache := ⟨default,Array.replicate p.slots default⟩
def Cache.get (a : Cache) (p : Plan) (i : Nat) := a.row[p.key i]?.getD default

/-- Carry the minimum in an unfinished group. Only write its
    aligned start to the circular array. -/
def push (p : Plan) (a : Cache) (i score : Nat) : Cache :=
  let x := Hit.mk i score
  let u := if p.more i = 0 then x else join x a.carry
  let row := if p.aligned i then a.row.setIfInBounds (p.key i) u else a.row
  ⟨u,row⟩

structure Live (p : Plan) (a : Cache) (f : Values) (start top : Nat) : Prop where
  size : a.row.size = p.slots
  partial_ok : start + p.more start ≤ top → a.carry = best f start (p.more start)
  stored : ∀ j, start ≤ j → j ≤ start + p.horizon → p.aligned j → j + p.more j ≤ top →
    a.get p j = best f j (p.more j)

variable {p : Plan} {a : Cache} {f g : Values} {i j top : Nat}

theorem begin_ok (p : Plan) (f : Values) (top : Nat) : Live p (blank p) f (top+1) top :=
  ⟨by simp [blank],by intros;omega,by intros;omega⟩

theorem survives (ready : Live p a f (i+1) top) (same : ∀ j, i < j → j ≤ top → f j = g j) :
    Live p (push p a i (g i)) g i top := by
  have part (fit : i+p.more i ≤ top) :
      (push p a i (g i)).carry = best g i (p.more i) := by
    by_cases last : p.more i = 0
    · simp [push,last,best,point]
    have eq := Plan.next (Nat.pos_of_ne_zero last)
    have prev := ready.partial_ok (by omega)
    have change := congr_best (i := i+1) (n := p.more (i+1)) (f := f) (g := g)
      (fun j lo hi => same j (by omega) (by omega))
    rw [push]
    dsimp only
    rw [ite_eq_right last,prev,change,eq,best]
    rfl
  refine ⟨?_,part,?_⟩
  · simp only [push];split <;> simp [ready.size]
  intro j low high aligned fits
  by_cases eq : i = j
  · subst j
    rw [← part fits]
    have small : p.key i < a.row.size := by rw [ready.size];exact p.room _
    simp [Cache.get,push,aligned,small]
  have old := ready.stored j (by omega) (by omega) aligned fits
  rw [← congr_best (f := f) (g := g) (i := j) (n := p.more j)
    (fun k l h => same k (by omega) (by omega)),← old]
  by_cases start : p.aligned i
  · have diff := Plan.apart start aligned (by omega) high
    simp [Cache.get,push,start,diff]
  · simp [Cache.get,push,start]

end RCompress.RMQ
