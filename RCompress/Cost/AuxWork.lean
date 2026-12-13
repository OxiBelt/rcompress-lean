import RCompress.Formats.Brotli.OptimalBook

namespace RCompress.Brotli.Run.Aux
open Deflate.Describe.Joint (Tariff)

def expand (n : Nat) : List (List Nat) :=
  match n with
  | 0 => [[]]
  | k+1 => (List.range 6).flatMap fun w => (expand k).map (w::·)

def exhaustive (n budget : Nat) :=
  (expand n).filter (fun es => area es == budget)

def ways : Nat → Array Nat
  | 0 => Array.ofFn fun i : Fin 33 => if i.val = 0 then 1 else 0
  | n+1 =>
    let prev := ways n
    Array.ofFn fun i : Fin 33 =>
      ((List.range 6).map (fun w => if slot w ≤ i.val then prev[i.val-slot w]?.getD 0 else 0)).sum

theorem membership (n b : Nat) (es : List Nat) :
    es ∈ exhaustive n b ↔ es.length = n ∧ Small es ∧ area es = b := by
  have all n es : es ∈ expand n ↔ es.length = n ∧ Small es := by
    induction n generalizing es with
    | zero => cases es <;> simp [expand,Small]
    | succ n ih =>
      cases es with
      | nil => simp [expand]
      | cons d es =>
        simp [expand,ih,Small,and_comm,and_assoc,and_left_comm]
  simp [exhaustive,all,and_assoc]

theorem distinct (n b : Nat) : (exhaustive n b).Nodup := by
  have disjoint : (expand n).Nodup := by
    induction n with
    | zero => simp [expand]
    | succ n ih =>
      rw [expand,List.Nodup,List.pairwise_flatMap]
      constructor
      · intro w _
        rw [List.pairwise_map]
        exact List.Pairwise.imp (by simp) ih
      · refine List.Pairwise.imp ?_ (show (List.range 6).Nodup from List.nodup_range)
        intro i j diff x hx y hy
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
        simp [diff]
  exact disjoint.sublist List.filter_sublist

theorem count (n b : Nat) (cap : b ≤ 32) :
    (ways n)[b]?.getD 0 = (exhaustive n b).length := by
  have inside : b < 33 := Nat.lt_succ_of_le cap
  induction n generalizing b with
  | zero =>
    by_cases eq : b = 0
    · simp [ways,eq,exhaustive,expand]
    · simp [ways,inside,exhaustive,expand,eq,Ne.symm eq]
  | succ n ih =>
    simp only [ways,Array.getElem?_ofFn,inside,↓reduceDIte,Option.getD_some,
      exhaustive,expand,List.filter_flatMap,List.length_flatMap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro w _
    rw [List.filter_map,List.length_map]
    split
    next fit =>
      rw [ih _ (by omega) (by omega)]
      unfold exhaustive
      congr 2
      funext es
      simp only [Function.comp_apply,area_cons]
      exact Bool.eq_iff_iff.mpr (by simp;omega)
    next no =>
      symm
      apply List.length_eq_zero_iff.mpr
      apply List.filter_eq_nil_iff.mpr
      intro es _
      simp
      omega

theorem full_space :
    (exhaustive 18 32).length = 24996320379 ∧
    (exhaustive 16 32).length = 2402589835 ∧
    (exhaustive 15 32).length = 706619280 := by
  rw [← count 18 32 (by decide),← count 16 32 (by decide),← count 15 32 (by decide)]
  decide +kernel

def branches := grids.length * clOrder.length * 33 * 6
def unshared := grids.length * (skips.map (fun k => (clOrder.drop k).length)).sum * 33 * 6

theorem shape : branches = 128304 ∧ unshared = 349272 := by decide +kernel

theorem options_bound (bs : List Piece) : (candidates bs).length ≤ 126 := by
  have each (g : Grid) : (frontier (tariff bs g)).length ≤ 3 := List.length_filterMap_le ..
  have many (gs : List Grid) :
      (gs.flatMap (fun g => frontier (tariff bs g))).length ≤ 3*gs.length := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons];have := each g;omega
  have more := many grids
  rw [show grids.length = 36 by decide +kernel] at more
  have few : (singletons bs).length ≤ 18 := List.length_filterMap_le ..
  rw [candidates,regulars,List.length_append]
  omega

theorem input_work (v : Nat) (ws : List Nat) :
    ((pieces v ws).map Piece.size).sum = ws.length ∧ (pieces v ws).length ≤ ws.length := by
  cases ws with
  | nil => simp [pieces]
  | cons w ws =>
    let k := Deflate.Describe.span w ws
    obtain ⟨sizes,count⟩ := input_work (anchor v w) (ws.drop k)
    have low : k ≤ ws.length := by
      have h := congrArg List.length (Deflate.Describe.after w ws).1
      change _ = (List.replicate k w ++ _).length at h
      rw [List.length_append,List.length_replicate] at h;omega
    rw [pieces]
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    unfold k at sizes count low
    rw [sizes]
    rw [List.length_drop] at count ⊢
    omega
termination_by ws.length
decreasing_by subst_vars;simp;omega

end RCompress.Brotli.Run.Aux
