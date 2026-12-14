import RCompress.Core.BudgetFront

namespace RCompress.SeriesCost.Events

/-- Logical head-to-head comparisons of a stable list merge. -/
def tests : List Drop → List Drop → Nat
  | [],_ | _,[] => 0
  | x::xs,y::ys =>
    if before x y then 1 + tests xs (y::ys) else 1 + tests (x::xs) ys

theorem test_limit (xs ys : List Drop) : tests xs ys ≤ xs.length + ys.length := by
  induction xs,ys using tests.induct with
  | case1 | case2 => simp [tests]
  | case3 x xs y ys p ih => rw [tests,ite_eq_left p];simp only [List.length_cons] at *;omega
  | case4 x xs y ys p ih => rw [tests,ite_eq_right p];simp only [List.length_cons] at *;omega

/-- Instrument the divide-and-conquer semantics. Charge just key
    comparisons. Tail-call lowering is not needed for this bound. -/
def priced : Nat → List Drop → List Drop × Nat
  | 0,es => (es,0)
  | _+1,[] => ([],0)
  | _+1,[x] => ([x],0)
  | h+1,a::b::es =>
    let pair := List.MergeSort.Internal.splitInTwo ⟨a::b::es,rfl⟩
    let l := priced h pair.1.val
    let r := priced h pair.2.val
    (l.1.merge r.1 before,l.2+r.2+tests l.1 r.1)

theorem measured (h : Nat) (es : List Drop) (cap : es.length ≤ 2^h) :
    (priced h es).1 = es.mergeSort before ∧ (priced h es).2 ≤ es.length*h := by
  induction h generalizing es with
  | zero =>
    rcases es with _|⟨a,_|_⟩
    · simp [priced]
    · simp [priced]
    · simp at cap
  | succ h ih =>
    rcases es with _|⟨a,_|⟨b,es⟩⟩
    · simp [priced]
    · simp [priced]
    · let pieces := List.MergeSort.Internal.splitInTwo ⟨a::b::es,rfl⟩
      have left := pieces.1.property
      have right := pieces.2.property
      rw [Nat.pow_succ] at cap
      obtain ⟨ls,lc⟩ := ih pieces.1.val (by omega)
      obtain ⟨rs,rc⟩ := ih pieces.2.val (by omega)
      constructor
      · rw [priced,List.mergeSort]
        exact congrArg (fun v => List.merge v (priced h pieces.2.val).1 before) ls |>.trans
          (congrArg (fun v => List.merge (pieces.1.val.mergeSort before) v before) rs)
      · let n := (a::b::es).length
        have sum : pieces.1.val.length + pieces.2.val.length = n := by unfold n;omega
        have t := test_limit (priced h pieces.1.val).1 (priced h pieces.2.val).1
        rw [ls,rs,List.length_mergeSort,List.length_mergeSort,sum,← ls,← rs] at t
        have units := Nat.add_le_add lc rc
        rw [← Nat.add_mul,sum] at units
        rw [priced,Nat.mul_succ]
        exact Nat.add_le_add units t

def height (n : Nat) := if n ≤ 1 then 0 else (n-1).log2+1

theorem levels (n : Nat) : n ≤ 2^height n := by
  unfold height
  split
  · omega
  · have := Nat.lt_log2_self (n := n-1); omega

theorem sorting (s : Summary) :
    let h := height s.events.length
    let result := priced h (s.events.filter (natural s.low))
    result.1 = arrange s ∧ result.2 ≤ s.events.length*h := by
  have le := List.length_filter_le (p := natural s.low) (l := s.events)
  obtain ⟨same,cap⟩ := measured _ _ (Nat.le_trans le (levels _))
  exact ⟨same,Nat.le_trans cap (Nat.mul_le_mul_right _ le)⟩

end RCompress.SeriesCost.Events
