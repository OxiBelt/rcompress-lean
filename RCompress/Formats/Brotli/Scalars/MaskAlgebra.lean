import RCompress.Formats.Brotli.Scalars.MaskIdentity

namespace RCompress.Brotli.Scalars

namespace Mask

theorem comm (a b : Mask) : meet a b = meet b a := by
  apply ext;intro p;rw [intersection,intersection,and_comm]

theorem assoc (a b c : Mask) : meet (meet a b) c = meet a (meet b c) := by
  apply ext;intro p;rw [intersection,intersection,intersection,intersection,and_assoc]

theorem idem (a : Mask) : meet a a = a := by
  apply ext;intro p;simp [intersection]

theorem unit (a : Mask) : meet any a = a := by
  apply ext;intro p;simp [intersection,top]

theorem absorbing (a : Mask) : meet reject a = reject := by
  apply ext;intro p;simp [intersection,bottom]

def combine (xs : List Mask) := xs.foldl meet any

theorem acceptsFold (xs : List Mask) (s : Mask) (p : Parameter) :
    (xs.foldl meet s).Allows p ↔ s.Allows p ∧ ∀ a ∈ xs, a.Allows p := by
  induction xs generalizing s with
  | nil => simp
  | cons a xs ih => rw [List.foldl_cons,ih,intersection,List.forall_mem_cons,and_assoc]

theorem all (xs : List Mask) (p : Parameter) :
    (combine xs).Allows p ↔ ∀ a ∈ xs, a.Allows p := by
  rw [combine,acceptsFold,and_iff_right (top _)]

theorem append (xs ys : List Mask) :
    combine (xs++ys) = meet (combine xs) (combine ys) := by
  apply ext;intro p;rw [intersection,all,all,all,List.forall_mem_append]

theorem permute {xs ys : List Mask} (h : xs.Perm ys) : combine xs = combine ys := by
  apply ext;intro p;rw [all,all]
  exact forall_congr' (fun _ => imp_congr_left h.mem_iff)

end Mask

end RCompress.Brotli.Scalars
