import RCompress.Formats.Brotli.Scalars.CompletionTest

namespace RCompress.Brotli.Scalars

namespace Mask

/-- Syntactic condition on a source prefix, independent of the
    proposed target or the parameter. -/
inductive Aligned : Bytes → Prop where
  | empty : Aligned []
  | more {x xs} : x ≠ [] → x.length = Scalars.width x → Aligned xs → Aligned (x++xs)

theorem leftPrefix (a : Mask) : Aligned a.input := by
  apply Aligned.more (fullSize a).1 (fullSize a).2.1
  generalize 4-a.before.length = n
  induction n with
  | zero => exact .empty
  | succ n ih =>
    rw [List.replicate_succ]
    exact .more (x := [128]) (by decide) (by decide) ih

theorem appendAction {xs : Bytes} (ok : Aligned xs) (p : Parameter) (ys : Bytes) :
    wire true p (xs++ys) = wire true p xs ++ wire true p ys := by
  have strip {x : Bytes} (ne : x ≠ []) (len : x.length = Scalars.width x) (tail : Bytes) :
      wire true p (x++tail) = move (displacement p) x ++ wire true p tail := by
    rw [splitWord _ _ ne len (extent ..).symm,scalar]
    exact ⟨rfl,rfl⟩
  induction ok with
  | empty =>
    have z : wire true p [] = [] := by rw [wire,applyUnits,ite_eq_left rfl]
    rw [List.nil_append,z,List.nil_append]
  | more head size _ ih =>
    rw [List.append_assoc,strip head size,strip head size,ih,List.append_assoc]

theorem factor {xs ys : Bytes} (ok : Aligned xs) (len : xs.length = ys.length)
    (p : Parameter) (u v : Bytes) :
    wire true p (xs++u) = ys++v ↔ wire true p xs = ys ∧ wire true p u = v := by
  rw [appendAction ok]
  have same : (wire true p xs).length = ys.length := by rw [wire,units_length,len]
  exact ⟨fun h => List.append_inj h same,fun h => by rw [h.1,h.2]⟩

theorem badCut :
    wire true 1 ([192]++[255]) ≠ wire true 1 [192] ++ wire true 1 [255] := by decide +kernel

end Mask

end RCompress.Brotli.Scalars
