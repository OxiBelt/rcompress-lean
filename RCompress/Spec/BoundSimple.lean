import RCompress.Spec.SimpleSupport
import RCompress.Spec.WidthStop
import RCompress.Spec.FlatGrammar
import RCompress.Formats.Brotli.FastPrefix

namespace RCompress.Brotli.Bounded
open Wire PrefixCode

variable {n cap : Nat} {ids : List Nat} {skew : Bool} {c : Code} {xs rest : Bits}

theorem used_ids (size : 1 ≤ ids.length ∧ ids.length ≤ 4) (good : simpleBook n ids skew = some c) :
    ∀ i, c.Active i ↔ i ∈ ids := by
  unfold simpleBook at good
  split at good
  next valid =>
    have range i h := of_decide_eq_true (List.all_eq_true.mp valid.2 i h)
    split at good
    next s =>
      cases good
      intro i
      exact (show s = i ↔ i ∈ [s] by simp [eq_comm])
    next neq =>
      have enough : 2 ≤ ids.length := by
        by_cases low : ids.length = 1
        · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp low
          exact False.elim (neq a rfl)
        · omega
      obtain ⟨_,_,rfl⟩ := Run.complete_inv good
      exact Run.Tiny.assigned enough size.2 range skew
  next => contradiction

theorem limited_ids (size : 1 ≤ ids.length ∧ ids.length ≤ 4) (good : simpleBook n ids skew = some c) :
    c.Limited cap ↔ ids.all (· < cap) := by
  simp [Code.Limited,used_ids size good]

/-- Read the fields at the original width even when the active
    alphabet is restricted. Test the identifiers before assigning. -/
def selected (n cap : Nat) : Grammar Code := do
  let count ← Grammar.field 2
  let ids ← Grammar.fields (alphabetBits n) (count+1)
  let skew ← if count = 3 then Grammar.bit else pure false
  if ids.all (· < cap) then Grammar.requireSome (simpleBook n ids skew) else Grammar.reject

theorem selected_iff : (selected n cap).run xs = some (c,rest) ↔
    (simple n).run xs = some (c,rest) ∧ c.Limited cap := by
  rw [selected,simple,Grammar.run_bind,Grammar.run_bind,Grammar.run_field]
  cases head : readLow 2 xs with
  | none => simp
  | some pair =>
    obtain ⟨k,data⟩ := pair
    have small := (readLow_iff.mp head).1
    simp only [Option.bind_some,Grammar.run_bind]
    cases fields : (Grammar.fields (alphabetBits n) (k+1)).run data with
    | none => simp
    | some result =>
      obtain ⟨ids,bits⟩ := result
      have size : ids.length = k+1 := (readFields_iff.mp fields).1
      have len : 1 ≤ ids.length ∧ ids.length ≤ 4 := by omega
      simp only [Option.bind_some]
      have done (order : Grammar Bool) :
          (do
            let skew ← order
            if ids.all (· < cap) then Grammar.requireSome (simpleBook n ids skew) else Grammar.reject).run
              bits = some (c,rest) ↔
            (do
              let skew ← order
              Grammar.requireSome (simpleBook n ids skew)).run bits = some (c,rest) ∧ c.Limited cap := by
        simp only [Grammar.run_bind]
        cases order.run bits with
        | none => simp
        | some word =>
          obtain ⟨skew,tail⟩ := word
          simp only [Option.bind_some,require_iff]
          split
          next fit =>
            simp only [require_iff]
            exact ⟨fun h => ⟨h,(limited_ids len h.1).mpr fit⟩,And.left⟩
          next bad =>
            simp only [Grammar.run_reject,reduceCtorEq,false_iff]
            exact fun h => bad ((limited_ids len h.1.1).mp h.2)
      split
      · exact done Grammar.bit
      · exact done (pure false)

end RCompress.Brotli.Bounded
