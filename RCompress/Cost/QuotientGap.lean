import RCompress.Cost.FSEGap
import RCompress.Cost.ZstdQuotient

namespace RCompress.Zstd.Quotient
open RCompress.Zstd.Seq FSE Wire

def Class.Valid (x : Class) := x.ll < 4 ∧ x.ml < 3
def lift (x : Class) : States := ⟨16*x.ll,0,16*x.ml⟩
def gap (a b : Class) := penalty a.ll b.ll + penalty a.ml b.ml

theorem gap_le (a b : Class) : gap a b ≤ 2 :=
  Nat.add_le_add (penalty_le ..) (penalty_le ..)

variable {a b : Class} {x y : States} {q : Sequence}

theorem Class.Valid.lift_ok (ok : a.Valid) : (lift a).Below defaults ∧ project (lift a) = a := by
  rw [← fits]
  cases a
  simp only [lift,small,project,mat,lit,Class.mk.injEq,Class.Valid] at ok ⊢
  omega

theorem class_valid (ok : x.Below defaults) : (project x).Valid := by
  have := (fits _).mpr ok
  simp only [small,Class.Valid,project,lit,mat] at *
  omega

theorem lift_penalty (a b : Class) :
    penalty (lift a).ll (lift b).ll + penalty (lift a).ml (lift b).ml = gap a b := by
  simp [lift,gap,penalty]

theorem projected_penalty (a b : States) :
    gap (project a) (project b) ≤ penalty a.ll b.ll + penalty a.ml b.ml := by
  unfold gap project penalty lit mat
  dsimp only
  repeat' first | omega | split

theorem moves {s u v : States} {bs cs : Bits}
    (left : previous defaults s u = some (x,bs))
    (right : previous defaults s v = some (y,cs))
    (llok : s.ll < 36) (mlok : s.ml < 53) :
    bs.length + gap (project x) (project y) ≤
      cs.length + (penalty u.ll v.ll + penalty u.ml v.ml) := by
  simp only [previous,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at left right
  obtain ⟨l,bl,L₁,o,bo,O₁,m,bm,M₁,rfl,rfl⟩ := left
  obtain ⟨k,cl,L₂,p,co,O₂,n,cm,M₂,rfl,rfl⟩ := right
  have litGap := Table.gap (ll_layout llok) (Table.linear_sound L₁) (Table.linear_sound L₂)
  have matGap := Table.gap (ml_layout mlok) (Table.linear_sound M₁) (Table.linear_sound M₂)
  have charge := projected_penalty ⟨l,o,m⟩ ⟨k,p,n⟩
  simp only [List.length_append,of_length O₁,of_length O₂] at charge ⊢
  omega

theorem step_bound (va : a.Valid) (vb : b.Valid) (active : Defaultable q) :
    let one := applySymbols (codes q) a
    let two := applySymbols (codes q) b
    one.1.Valid ∧ two.1.Valid ∧ one.2 + gap one.1 two.1 ≤ two.2 + gap a b := by
  obtain ⟨⟨x,bs⟩,left⟩ := previous_exists active va.lift_ok.1
  obtain ⟨⟨y,cs⟩,right⟩ := previous_exists active vb.lift_ok.1
  have first := previous_cost left
  have second := previous_cost right
  rw [va.lift_ok.2] at first
  rw [vb.lift_ok.2] at second
  rw [first,second]
  have m := moves left right
    (Band.find_lt lit_valid (Nat.zero_le q.literals) (Nat.lt_succ_of_le active.1.1))
    (Band.find_lt match_valid active.1.2.1 (Nat.lt_succ_of_le active.1.2.2))
  rw [lift_penalty] at m
  exact ⟨class_valid ((previous_spec left).1.fits defaults_size),
    class_valid ((previous_spec right).1.fits defaults_size),m⟩

theorem future (va : a.Valid) (vb : b.Valid) (qs : List Sequence)
    (valid : ∀ q ∈ qs, Defaultable q) :
    projected a qs ≤ projected b qs + gap a b := by
  induction qs generalizing a b with
  | nil => simp [projected]
  | cons q qs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp valid
    obtain ⟨one,two,step⟩ := step_bound va vb head
    have rest := ih one two tail
    rw [projected,projected]
    generalize applySymbols (codes q) a = f at *
    generalize applySymbols (codes q) b = g at *
    cases f;cases g
    dsimp only at *
    omega

end RCompress.Zstd.Quotient
