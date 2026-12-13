import RCompress.Algorithms.AuxIsolate
import RCompress.Cost.FlatFee

namespace RCompress.Brotli.Run.Dual
open Wire PrefixCode
open Deflate.Describe.Joint (fees plus plus_some Tariff Amount)

/-- Units of 1/32 bit. The shadow price is per Kraft slot.
    A finite sentinel for unavailable letters can only weaken the bound. -/
def fee (p d : Nat) (price : Amount) :=
  match price with
  | none => 1048576
  | some x => 32*(x+FlatCost.penalty d) + p*Aux.slot d

def least (f : Nat → Nat) := (((List.range 6).map f).min?).getD 0
def lower (p : Nat) (R : Tariff) (i : Nat) := least fun d => fee p d (R i d)
def sum (p : Nat) (R : Tariff) (ws : List Nat) := (ws.map (lower p R)).sum

variable {p k i d n : Nat} {R : Tariff} {ws es : List Nat}

theorem minimum (f : Nat → Nat) (cap : d < 6) : least f ≤ f d := by
  have inside : f d ∈ (List.range 6).map f := List.mem_map.mpr ⟨d,List.mem_range.mpr cap,rfl⟩
  have ne := List.ne_nil_of_mem inside
  rw [least,List.min?_eq_some_min ne,Option.getD_some]
  exact List.min_le_of_mem inside

theorem single (p : Nat) (cap : d < 6) (hit : R i d = some k) :
    lower p R i ≤ 32*(k+FlatCost.penalty d) + p*Aux.slot d := by
  apply Nat.le_trans (minimum _ cap)
  rw [hit,fee];exact Nat.le_refl _

theorem relaxed (p : Nat) (small : Aux.Small es) (priced : fees R ws es = some n) :
    sum p R ws ≤ 32*(n+FlatCost.above es)+p*Aux.area es := by
  induction ws generalizing es n with
  | nil => exact Nat.zero_le _
  | cons w ws ih =>
    have add : sum p R (w::ws) = lower p R w + sum p R ws := rfl
    rw [add]
    rw [fees] at priced
    obtain ⟨a,b,first,next,rfl⟩ := plus_some.mp priced
    cases es with
    | nil =>
      have head := single p (by decide : 0 < 6) (i := w) (R := R) (k := a) first
      have tail := ih small next
      rw [show FlatCost.penalty 0 = 0 by rfl,show Aux.slot 0 = 0 by rfl,Nat.mul_zero] at head
      omega
    | cons d es =>
      obtain ⟨lo,after⟩ := List.forall_mem_cons.mp small
      have head := single p lo (R := R) (k := a) (i := w) first
      have tail := ih after next
      have cost : FlatCost.above (d::es) = FlatCost.penalty d + FlatCost.above es := rfl
      rw [cost,Aux.area_cons,Nat.mul_add p];omega

end RCompress.Brotli.Run.Dual
