import RCompress.Formats.Zlib.Preset.KeyBound

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

namespace Project
open Deflate

/-- Shared trace plan. The bounded marking algorithm stops once no
    subsequent token can reach the initial history. -/
@[noinline] def positions (t : Task) (w : Nat) :=
  (Credit.plan (Fused.policy w).window t.tokens 0 {}).toList

@[noinline] def pull (js : List Nat) (a : Image) := Credit.collect js a.recent.toArray

variable {t : Task} {w k : Nat} {a : Image} {y : Bytes}

theorem planned (ok : t.Admits w k (a.history w) y) :
    positions t w = Credit.indices t.tokens :=
  Credit.planned ok.1

theorem pullEq (ok : t.Admits w k (a.history w) y) :
    pull (positions t w) a = key t (a.history w) := by
  have low := (Credit.possible.mp ⟨_,ok.1⟩).2.1
  have h : (a.history w).length ≤ w := by
    rw [Image.history,List.length_reverse];exact List.length_take_le ..
  rw [pull,planned ok,key,Credit.pack,Image.history,List.reverse_reverse,Credit.collect,Credit.collect]
  apply List.map_congr_left
  intro i mem
  have lt := Credit.below (Credit.membership.mp mem)
  rw [List.getElem?_toArray,List.getElem?_toArray,List.getElem?_take,ite_eq_left (by omega : i < w)]

theorem boundPlan (ok : t.Admits w k (a.history w) y) :
    let work := Credit.effort (Fused.policy w).window t.tokens 0
    work.1 ≤ min t.tokens.length (min w 32768) ∧ work.2 ≤ min w 32768 ∧
    (positions t w).length ≤ min (min w 32768) k := by
  have size := (bound ok).1
  rw [key,Credit.pack_size,←planned ok] at size
  have c := Credit.budget ok.1 0
  simp only [Fused.policy,Nat.sub_zero] at *
  rw [Nat.min_comm 32768 w] at c ⊢
  exact ⟨c.1,c.2,size⟩

end Project

end Catalogue

end RCompress.Zlib.Preset
