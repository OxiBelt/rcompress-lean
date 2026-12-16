import RCompress.Formats.Zstd.Reverse.PriceOrientation
import RCompress.Formats.Zstd.Reverse.DeferredBank

namespace RCompress.Zstd.Backward.Deferred.Reduce
open Anchor

def Simple : Pattern → Prop
  | .three _ _ _ _ _ z _ f => z = true ∧ f = false
  | _ => True

instance (s : Pattern) : Decidable (Simple s) := by cases s <;> simp only [Simple] <;> infer_instance

def recent (f : Bool) (a b : Nat) := if f then a else b

def shorten : Pattern → Pattern × Nat
  | .three a b c x y z t f =>
    if z = false ∧ c+1 = recent f a b then
      (.two a b x y false,charge t 2)
    else (.three a b c x y true t false,0)
  | s => (s,0)

structure Equivalent (old : Pattern) (result : Pattern × Nat) : Prop where
  valid : result.1.Valid
  subset : result.1.targets ⊆ old.targets
  empty : result.1.book.isEmpty = old.book.isEmpty
  amount : ∀ r l, result.2 + due result.1.book r l = due old.book r l

theorem Equivalent.self {s : Pattern} (ok : s.Valid) : Equivalent s (s,0) :=
  ⟨ok,fun _ h => h,rfl,fun _ _ => Nat.zero_add _⟩

theorem Equivalent.thenPay {s a : Pattern} {n : Nat} {t : Pattern × Nat}
    (one : Equivalent s (a,n)) (two : Equivalent a t) : Equivalent s (t.1,n+t.2) :=
  ⟨two.valid,fun _ h => one.subset (two.subset h),two.empty.trans one.empty,by
    intro r l
    change (n+t.2)+due t.1.book r l = _
    rw [Nat.add_assoc,two.amount];exact one.amount ..⟩

theorem correct {s : Pattern} (ok : s.Valid) : Equivalent s (shorten s) := by
  cases s with
  | nil | one | two => exact Equivalent.self ok
  | three a b c x y z t f =>
    have ⟨ab,ac,bc⟩ : a ≠ b ∧ a ≠ c ∧ b ≠ c := by simp [Pattern.Valid,Pattern.targets] at ok;grind
    rw [shorten]
    split
    next hard =>
      refine ⟨by simp [Pattern.Valid,Pattern.targets,ab],by simp [Pattern.targets],rfl,?_⟩
      intro r l
      obtain ⟨rfl,edge⟩ := hard
      cases f with
      | true =>
        have cut := known ab ac bc edge t r l
        simp only [due,Pattern.book,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ite_true,third] at *
        omega
      | false =>
        have cut := known ab.symm bc ac edge t r l
        simp only [due,Pattern.book,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
          Bool.false_eq_true,ite_false,third] at *
        omega
    next allowed =>
      refine ⟨ok,fun _ h => h,rfl,?_⟩
      intro r l
      have same : (third (if f then a else b) (if f then b else a) c z t).pay r l =
          (third b a c true t).pay r l := by
        cases f
        · exact (rest ab.symm bc ac allowed t r l).trans
            (rest ab ac bc (pos := true) (by simp) t r l)
        · exact rest ab ac bc allowed t r l
      cases f <;> simp [due,Pattern.book,third] at same ⊢ <;> exact same.symm

theorem simple (s : Pattern) : Simple (shorten s).1 := by
  cases s with
  | nil | one | two => trivial
  | three =>
    rw [shorten]
    split
    · trivial
    · exact ⟨rfl,rfl⟩

end RCompress.Zstd.Backward.Deferred.Reduce
