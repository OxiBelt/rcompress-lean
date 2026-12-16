import RCompress.Formats.Zstd.Templates.DeferredOffer

namespace RCompress.Zstd.Templates
open Wire Huffman

def previous (old : Option Book) (xs : Bytes) : Option Pairs.Origin := do
  let b ← old
  let a ← Pairs.identify b
  if xs.all (fun x => decide (Pairs.Inside a x)) then some a else none

theorem reusable {old : Option Book} {xs : Bytes} {a : Pairs.Origin} :
    previous old xs = some a ↔ old = some (Pairs.book a) ∧ Pairs.Valid a xs := by
  constructor
  · intro h
    obtain ⟨b,oldEq,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hit,done⟩ := Option.bind_eq_some_iff.mp rest
    split at done
    next live =>
      cases done
      rw [oldEq,Pairs.identify_iff.mp hit]
      exact ⟨rfl,fun x mem => of_decide_eq_true (List.all_eq_true.mp live x mem)⟩
    next => contradiction
  · rintro ⟨rfl,ready⟩
    have h : Pairs.identify (Pairs.book a) = some a := Pairs.identify_iff.mpr rfl
    simpa [previous,h,List.all_eq_true,Pairs.Valid] using ready

theorem reuseBill (a : Pairs.Origin) (n : Nat) :
    (Plan.mk a false).bill n = Literals.fee n + size n := by
  simp [Plan.bill,Plan.overhead,Plan.tree]

theorem saving (a b : Pairs.Origin) (n : Nat) :
    (Plan.mk a false).bill n + 5 ≤ (Plan.mk b true).bill n ∧
    (Plan.mk b true).bill n ≤ (Plan.mk a false).bill n + 14 := by
  have lo := (Reduction.limits b).1
  have actual := (Reduction.compactBound b).2.1
  have cap := (Reduction.compactBound b).2.2
  simp only [Plan.bill,Plan.overhead,Plan.tree,↓reduceIte,
    Bool.false_eq_true,List.length_nil]
  omega

end RCompress.Zstd.Templates
