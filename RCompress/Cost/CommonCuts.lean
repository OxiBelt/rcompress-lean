import RCompress.Cost.CutIntersect
import RCompress.Formats.Brotli.ClientSource

namespace RCompress.Brotli.Common

def Valid (d : Nat) (xs : List Client) := ∀ x ∈ xs, x.Valid d

def Supports (d c : Nat) (xs : List Client) := c ≤ d ∧ ∀ x ∈ xs, x.Has d c

def reduce (d : Nat) : List Client → Test
  | [] => ⟨d,.free,.free⟩
  | x::xs => (x.test d).merge (reduce d xs)

def gather (d : Nat) (xs : List Client) :=
  xs.foldl (fun p x => p.merge (x.test d)) (Test.mk d .free .free)

variable {d c : Nat} {xs ys : List Client}

theorem batch (d : Nat) (xs ys : List Client) :
    reduce d (xs++ys) = (reduce d xs).merge (reduce d ys) := by
  have init (t : Test) (size : t.cap ≤ d) :
      (Test.mk d .free .free).merge t = t := by
    have neutral (k : Nat) : (Test.mk d .free .free).atCut k = .free := by simp [Test.atCut]
    rw [Test.merge]
    dsimp only
    rw [Nat.min_eq_right size,neutral]
    simp [Anchor.intersect,Test.atCut]
  induction xs with
  | nil =>
    have bounded : (reduce d ys).cap ≤ d := by
      cases ys with
      | nil => exact Nat.le_refl _
      | cons x xs => exact Nat.le_trans (Nat.min_le_left ..) (Client.test_upper x d)
    exact (init _ bounded).symm
  | cons x xs ih => rw [List.cons_append,reduce,reduce,ih,Test.assoc]

theorem fold (d : Nat) (xs : List Client) : gather d xs = reduce d xs := by
  have id (x : Client) : reduce d [x] = x.test d := by
    rw [reduce,Test.comm,reduce,Test.merge]
    dsimp only
    rw [Nat.min_eq_right (Client.test_upper x d)]
    simp [Test.atCut,Anchor.intersect]
  have loop (ys : List Client) :
      xs.foldl (fun p x => p.merge (x.test d)) (reduce d ys) = reduce d (ys++xs) := by
    induction xs generalizing ys with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons,← id,← batch,ih,List.append_assoc,List.singleton_append]
  exact loop []

theorem characterization (ok : Valid d xs) :
    (reduce d xs).admit c = true ↔ Supports d c xs := by
  induction xs with
  | nil =>
    simp [Supports,reduce,Test.admit,Test.atCut,Anchor.accepts]
    grind
  | cons x xs ih =>
    rw [Valid,List.forall_mem_cons] at ok
    rw [reduce,Test.admit_merge,Client.truth ok.1,ih ok.2,Supports,Supports,List.forall_mem_cons]
    grind

theorem free (d : Nat) (xs : List Client) :
    (reduce d xs).interior = .free ↔ ∀ x ∈ xs, x.noWords := by
  have both (x y : Anchor) : x.intersect y = .free ↔ x = .free ∧ y = .free := by
    cases x <;> cases y <;> simp [Anchor.intersect]
    split <;> simp
  induction xs with
  | nil => simp [reduce]
  | cons x xs ih =>
    simp only [reduce,Test.merge,both,ih,List.forall_mem_cons]
    simp only [Client.test]
    split
    · simp_all
    next no => split <;> simp [no]

end RCompress.Brotli.Common
