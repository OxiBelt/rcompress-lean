import RCompress.Cost.TicketSet
import RCompress.Experiments.BurstWitness

namespace RCompress.Brotli.Encode.Optimal.Burst.Columns
open Cache Work

def queries (m : Config) (r : Recent) (ss : List Item) := (requests m r).length + menuCost ss

theorem savings (m : Config) (r : Recent) (ss : List Item) :
    queries m r ss + 19 ≤ factored m r ss := by
  have n : (neighbor r).length ≤ near r := by
    unfold neighbor;split <;> simp [near]
  have t := Work.total m r
  simp only [queries,factored,requests,List.length_append,List.length_cons,List.length_nil]
  omega

theorem credit (m : Config) (r : Recent) :
    (requests m r).length + 6 ≤ early m r 0 + early m r 1 + early m r 2 := by
  have h := numbers m r
  have n : (neighbor r).length ≤ near r := by
    unfold neighbor;split <;> simp [near]
  simp [requests,early]
  omega

theorem threshold (m : Config) (v : Live) (ss : List Item) (enough : 3 ≤ ss.length) :
    queries m v.base ss + 6 + 12*(ss.length-3) ≤ Work.ordinary m v ss := by
  match ss with
  | [] | [_] | [_,_] => simp at enough
  | a::b::c::ss =>
    have h0 := Nat.zero_le v.allowed.newest.val
    have h1 := rise _ h0
    have h2 := rise _ h1
    have x0 := scalarFloor m _ a h0
    have x1 := scalarFloor m _ b h1
    have x2 := scalarFloor m _ c h2
    have rest := Work.tail m _ ss (rise _ h2)
    have money := credit m v.base
    simp only [show ∀ v, (grow v).base = v.base from fun _ => rfl,
      show min 3 (0+1) = 1 by decide,show min 3 (1+1) = 2 by decide] at x1 x2
    simp only [queries,Work.ordinary,menuCost,List.length_cons,List.map_cons,List.sum_cons] at rest ⊢
    omega

theorem two : queries {} {} (sample 2) = 8 ∧ Work.ordinary {} (Cache.initial {}) (sample 2) = 7 :=
  by decide +kernel

theorem attained (n : Nat) :
    queries {} {} (sample (n+3)) = 10+2*n ∧
      Work.ordinary {} (Cache.initial {}) (sample (n+3)) = 16+14*n := by
  have a := filled n
  change 4+(2+(2+(2+menuCost (List.replicate n spare)))) = 10+2*n ∧
    2+(5+(9+Work.ordinary {} stopped (List.replicate n spare))) = 16+14*n
  omega

end RCompress.Brotli.Encode.Optimal.Burst.Columns
