import RCompress.Spec.BidWitness

namespace RCompress.PrefixCode.Bid
open Dual

structure Assignment where
  depths : List Nat
  gap : Nat
  deriving Repr,BEq

def mix (b p : Nat) : List Nat → Nat → Assignment
  | [],room => ⟨[],room⟩
  | f::fs,room =>
    let k := rebate b p f
    if k ≤ room then
      let v := mix b p fs (room-k)
      ⟨choose b p f::v.depths,v.gap⟩
    else
      let v := mix b p fs room
      ⟨choose b (p+1) f::v.depths,v.gap⟩

structure Mixed (b p : Nat) (xs : List Nat) (room : Nat) (v : Assignment) : Prop where
  stable : Witness b (p+1) xs v.depths
  less : v.gap ≤ room
  charged : PM.area b v.depths + v.gap = need b (p+1) xs + room
  skipped : need b (p+1) xs + room < need b p xs →
    ∃ f ∈ xs, v.gap < rebate b p f

variable {b p : Nat} {xs : List Nat}

theorem here (b p f : Nat) (fs : List Nat) :
    need b p (f::fs) = slots b (choose b p f) + need b p fs := rfl

theorem chosen (depth : 0 < b) (valid : Positive xs) (p room : Nat) :
    Mixed b p xs room (mix b p xs room) := by
  induction xs generalizing room with
  | nil =>
    refine ⟨.nil,Nat.le_refl _,?_,?_⟩
    · simp [mix,PM.area,need]
    · simp [need]
  | cons f fs ih =>
    obtain ⟨live,more⟩ := List.forall_mem_cons.mp valid
    rw [mix]
    have mass := equality b live p
    by_cases enough : rebate b p f ≤ room
    · rw [ite_eq_left enough]
      have tail := ih more (room-rebate b p f)
      have same := tail.charged
      have well := stable depth live (Nat.le_succ p) (Nat.le_refl _)
      refine ⟨.step well tail.stable,Nat.le_trans tail.less (Nat.sub_le ..),?_,?_⟩
      · simp only [PM.area_cons,here]
        unfold slots at mass ⊢
        omega
      · rw [here,here]
        intro over
        obtain ⟨a,hit,lt⟩ := tail.skipped (by omega)
        exact ⟨a,List.mem_cons_of_mem _ hit,lt⟩
    · rw [ite_eq_right enough]
      have tail := ih more room
      have well := stable depth live (Nat.le_refl (p+1)) (Nat.le_succ _)
      refine ⟨.step well tail.stable,tail.less,?_,?_⟩
      · simp only [PM.area_cons,here,slots]
        have := tail.charged;omega
      · exact fun _ => ⟨_,List.mem_cons_self,Nat.lt_of_le_of_lt tail.less (Nat.lt_of_not_ge enough)⟩

end RCompress.PrefixCode.Bid
