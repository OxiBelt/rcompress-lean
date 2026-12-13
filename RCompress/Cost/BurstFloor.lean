import RCompress.Cost.BurstTags

namespace RCompress.Brotli.Encode.Optimal.Burst.Work
open Cache

def check (m : Config) (v : Live) (s : Item) (i : Slot) :=
  if v.allowed.enabled i then (options m (view v.base i) (s.part v.base.last)).length else 0

def scalar (m : Config) (v : Live) (s : Item) := ((List.finRange 8).map (check m v s)).sum

def grow (v : Live) : Live := ⟨v.base,v.allowed.tick true⟩

def ordinary (m : Config) (v : Live) : List Item → Nat
  | [] => 0
  | s::ss => scalar m v s + ordinary m (grow v) ss

def menuCost (ss : List Item) := (ss.map fun s => (menu s).length).sum

def factored (m : Config) (r : Recent) (ss : List Item) := setup m r + menuCost ss

def early (m : Config) (r : Recent) (k : Nat) :=
  (tickets m r 7 - 2) +
  (if 1 ≤ k then tickets m r 3 else 0) +
  (if 2 ≤ k then tickets m r 1 else 0) +
  (if 3 ≤ k then tickets m r 0 else 0)

theorem scalarFloor (m : Config) (v : Live) (s : Item) {k : Nat} (low : k ≤ v.allowed.newest.val) :
    (menu s).length + early m v.base k ≤ scalar m v s := by
  have h := numbers m v.base
  have st : v.allowed.enabled 7 = true := rfl
  have one (le : 1 ≤ k) : v.allowed.enabled 3 = true := by
    change decide (v.allowed.newest.val ≥ 1) = true;exact decide_eq_true (by omega)
  have two (le : 2 ≤ k) : v.allowed.enabled 1 = true := by
    change decide (v.allowed.newest.val ≥ 2) = true;exact decide_eq_true (by omega)
  have three (le : 3 ≤ k) : v.allowed.enabled 0 = true := by
    change decide (v.allowed.newest.val ≥ 3) = true;exact decide_eq_true (by omega)
  have a : (if 1 ≤ k then tickets m v.base 3 else 0) ≤ check m v s 3 := by
    split
    next ok => rw [check,one ok,ite_eq_left rfl,hidden];omega
    next => omega
  have b : (if 2 ≤ k then tickets m v.base 1 else 0) ≤ check m v s 1 := by
    split
    next ok => rw [check,two ok,ite_eq_left rfl,hidden];omega
    next => omega
  have c : (if 3 ≤ k then tickets m v.base 0 else 0) ≤ check m v s 0 := by
    split
    next ok => rw [check,three ok,ite_eq_left rfl,hidden];omega
    next => omega
  have d : check m v s 7 = tickets m v.base 7 + (canSkip s.literals s.length).toNat := by
    rw [check,st,ite_eq_left rfl,hidden]
  simp only [scalar,early,localSize,eight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem rise (v : Live) {k : Nat} (lo : k ≤ v.allowed.newest.val) :
    min 3 (k+1) ≤ (grow v).allowed.newest.val := by
  change min 3 (k+1) ≤ min 3 (v.allowed.newest.val+1);omega

theorem constant (m : Config) (r : Recent) : 12 ≤ early m r 3 := by
  have := numbers m r
  change 12 ≤ tickets m r 7 - 2 + tickets m r 3 + tickets m r 1 + tickets m r 0
  omega

theorem tail (m : Config) (v : Live) (ss : List Item) (full : 3 ≤ v.allowed.newest.val) :
    menuCost ss + 12*ss.length ≤ ordinary m v ss := by
  induction ss generalizing v with
  | nil => exact Nat.le_refl _
  | cons s ss ih =>
    have step := scalarFloor m v s full
    have bound := ih (grow v) (rise v full)
    have := constant m v.base
    simp only [menuCost,List.map_cons,List.sum_cons,ordinary,List.length_cons] at bound ⊢
    omega

theorem balance (m : Config) (r : Recent) :
    early m r 0 + early m r 1 + early m r 2 + 2*early m r 3 =
      setup m r + 11 + 4*third r + 4*fourth r + near r := by
  have h := numbers m r
  rw [total]
  simp [early]
  omega

theorem saved (m : Config) (v : Live) (ss : List Item) (enough : 5 ≤ ss.length) :
    factored m v.base ss + 11 + 12*(ss.length-5) ≤ ordinary m v ss := by
  match ss with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => simp at enough
  | a::b::c::d::e::ss =>
    have h0 := Nat.zero_le v.allowed.newest.val
    have h1 := rise _ h0
    have h2 := rise _ h1
    have h3 := rise _ h2
    have h4 := rise _ h3
    have h5 := rise _ h4
    have x0 := scalarFloor m _ a h0
    have x1 := scalarFloor m _ b h1
    have x2 := scalarFloor m _ c h2
    have x3 := scalarFloor m _ d h3
    have x4 := scalarFloor m _ e h4
    have rest := tail m _ ss h5
    have budget := balance m v.base
    simp only [show ∀ v, (grow v).base = v.base from fun _ => rfl,
      show min 3 (0+1) = 1 by decide,show min 3 (1+1) = 2 by decide,
      show min 3 (2+1) = 3 by decide,show min 3 (3+1) = 3 by decide] at x1 x2 x3 x4
    simp only [factored,ordinary,menuCost,List.length_cons,List.map_cons,List.sum_cons] at rest ⊢
    omega

def sample : Nat → List Item
  | 0 => []
  | n+1 => Item.mk (List.replicate 4 65) 70 :: List.replicate n (Item.mk [] 70)

theorem tight :
    ordinary {} (Cache.initial {}) (sample 4) = 30 ∧ factored {} {} (sample 4) = 31 ∧
    ordinary {} (Cache.initial {}) (sample 5) = 44 ∧ factored {} {} (sample 5) = 33 :=
  by decide +kernel

end RCompress.Brotli.Encode.Optimal.Burst.Work
