import RCompress.Formats.Zstd.Joint.AdaptiveCapacity
import RCompress.Formats.Zstd.Joint.ProbeSynthesis

namespace RCompress.Zstd.Joined.Stored.Compact.Layout.Adaptive.Tree
open SIMD SIMD.Optimal

/-- Only the selected branch is charged. Other branches may be
    unreachable or exceed the stated resource limits. -/
def Fits (k g : Nat) : Nat → Nat → Tree → Prop
  | _, _, .done _ => True
  | 0, _, .ask .. => False
  | d+1, m, .ask ps next =>
    ps.length ≤ k ∧ ps.length ≤ m ∧ Fits k g d (m-ps.length) (next (flags ps g))

/-- This operation only supplies a finite cover for the proof. -/
def trim (k : Nat) : Nat → Nat → Tree → Tree
  | _, _, .done n => .done n
  | 0, _, .ask .. => .done 0
  | d+1, m, .ask ps next =>
    if ps.length ≤ k ∧ ps.length ≤ m then
      .ask ps (fun b => trim k d (m-ps.length) (next b))
    else .done 0

variable {k d m total g n : Nat} {t : Tree}

theorem preserve (ok : Fits k g d m t) : run g (trim k d m t) = run g t := by
  induction d generalizing m t with
  | zero =>
    cases t with
    | done => rfl
    | ask => contradiction
  | succ d ih =>
    cases t with
    | done => rfl
    | ask ps next =>
      rw [Fits] at ok
      rw [trim,ite_eq_left ⟨ok.1,ok.2.1⟩,run,run]
      exact ih ok.2.2

theorem branches {f : Nat → List Nat} {a : Nat}
    (bound : ∀ j, (f j).length ≤ a) (indices : List Nat) :
    (indices.flatMap f).length ≤ indices.length*a := by
  induction indices with
  | nil => simp
  | cons i is ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := bound i
    omega

theorem cover (t : Tree) (within : m ≤ total) (k d : Nat) :
    (trim k d m t).leaves.length ≤ SIMD.capacity (plan k total d m) := by
  induction d generalizing m t with
  | zero => cases t <;> exact live _
  | succ d ih =>
    cases t with
    | done => exact live _
    | ask ps next =>
      rw [trim]
      split
      next valid =>
        rw [leaves]
        have bound (j : Nat) :=
          ih (next (expand ps j)) (m := m-ps.length) (by omega)
        have count := branches (f := fun j =>
          (trim k d (m-ps.length) (next (expand ps j))).leaves) bound (List.range (ps.length+1))
        rw [List.length_range] at count
        exact Nat.le_trans count (Optimal.step _ _ within valid.1 valid.2)
      next => exact live _

theorem upper (ok : t.Correct n) (limited : ∀ g < n, Fits k g d m t)
    (within : m ≤ total) : n ≤ SIMD.capacity (plan k total d m) := by
  have good : (trim k d m t).Correct n :=
    fun g h => (preserve (limited g h)).trans (ok _ h)
  exact Nat.le_trans (distinguish good) (cover t within k d)

/-- The unsorted root queries have an unreachable high-cost branch. -/
def pair (lo : Nat) : Tree :=
  .ask [lo+1] (fun bs => .done (if bs.headD false then lo+1 else lo))

def witness : Tree :=
  .ask [4,2] fun flags =>
    match flags with
    | [false,false] => pair 0
    | [false,true] => pair 2
    | [true,true] => pair 4
    | _ => .ask (List.range 80) (fun _ => .done 0)

theorem example_ok (g : Nat) (small : g < 6) :
    run g witness = g ∧ Fits 2 g 2 3 witness := by
  have choices : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact ⟨rfl,by simp [witness,pair,Fits,flags]⟩

end RCompress.Zstd.Joined.Stored.Compact.Layout.Adaptive.Tree
