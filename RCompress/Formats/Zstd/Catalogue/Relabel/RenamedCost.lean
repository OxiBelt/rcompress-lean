import RCompress.Formats.Zstd.Catalogue.Relabel.WholeRewrite

namespace RCompress.Zstd.Catalogue.Relabel

open Retarget.Archive

variable {p q v : Policy} {f g : Route} {fr : Frame} {fs : List Frame}
  {xs ys zs : Bytes} {upper fuel : Nat}

theorem crossFrame (wire : FrameSpec fr xs) (tail : Bytes) (f g : Route) :
    (prefixBytes f fr (xs++tail)).length + fee g fr =
      (prefixBytes g fr (xs++tail)).length + fee f fr := by
  cases wire with
  | skip => rfl
  | @standard h blocks cs head body tr spec =>
    obtain ⟨r,ok,rfl,rfl⟩ := header_shape.mp spec
    have read : peel (r.bytes ++ body ++ tr ++ tail) = some (r,(body++tr)++tail) :=
      peelIff.mpr ⟨ok,by simp [List.append_assoc]⟩
    simp only [prefixBytes,read,List.length_append,fee]
    have left := difference r (f r.meaning.dictionary)
    have right := difference r (g r.meaning.dictionary)
    omega

theorem crossWalk (wire : Series fs xs) (limit : xs.length ≤ upper)
    (a : walk p q f upper fuel xs = some ys) (b : walk p v g upper fuel xs = some zs) :
    ys.length + fieldCost g fs = zs.length + fieldCost f fs := by
  induction wire generalizing fuel ys zs with
  | empty =>
    have e (p q : Policy) (f : Route) : walk p q f upper fuel [] = some [] := by
      cases fuel <;> simp [walk]
    rw [e] at a b
    cases a;cases b;rfl
  | @cons fr fs x xs first _ ih =>
    have ne : x++xs ≠ [] := List.ne_nil_of_length_pos (by
      rw [List.length_append];have := first.progress;omega)
    cases fuel with
    | zero => simp [walk,ne] at a
    | succ k =>
      simp only [walk,ne,↓reduceIte,readWith_eq limit,first.read,Option.bind_eq_bind,
        Option.bind_some] at a b
      split at a
      next =>
        split at b
        next =>
          obtain ⟨y,one,endA⟩ := Option.bind_eq_some_iff.mp a
          obtain ⟨z,two,endB⟩ := Option.bind_eq_some_iff.mp b
          cases endA;cases endB
          rw [List.length_append] at limit
          have next := ih (by omega) one two
          have this := crossFrame first xs f g
          simp only [List.length_append,fieldCost,List.map_cons,List.sum_cons] at next ⊢
          omega
        next => contradiction
      next => contradiction

theorem compareBytes (wire : Series fs xs) (a : rewrite p q f xs = some ys)
    (b : rewrite p v g xs = some zs) :
    ys.length ≤ zs.length ↔ fieldCost f fs ≤ fieldCost g fs := by
  rw [rewrite] at a b
  split at a
  next => contradiction
  next ne =>
    rw [ite_eq_right ne] at b
    have same := crossWalk wire (Nat.le_refl _) a b
    omega

end RCompress.Zstd.Catalogue.Relabel
