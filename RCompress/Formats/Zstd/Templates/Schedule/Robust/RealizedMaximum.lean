import RCompress.Formats.Zstd.Templates.Schedule.Robust.PhysicalRegret

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

variable {xs : List Bytes} {bs : List Block} {t : State} {r : Nat}

theorem physicalCounter (ok : Fits xs) (held : Locked none xs bs t) (less : r < (predict xs).risk) :
    ∃ x : Bytes, x.length ≤ 38 ∧
      ∀ tail u, Locked t [x] tail u →
        (frame (xs++[x])).length + r < (wrap (bs++tail)).length := by
  obtain ⟨ms,n,path,exit,le⟩ := project held
  rw [predict,decision] at less
  obtain ⟨x,lim,worse⟩ := counter path less
  rw [exit] at worse
  refine ⟨x,lim,?_⟩
  intro tail u last
  have bound := wrapLower bs last
  have good : Fits [x] := by simpa [Fits] using (show x.length ≤ 131072 by omega)
  rw [forecast (appFits ok good)]
  have join : jobs (xs++[x]) = jobs xs ++ [job x] := List.map_append
  rw [predicted,join]
  change 6+value none (jobs xs ++ [job x])+r < _
  change 6+(Group.body bs).length+value t [job x] ≤ _ at bound
  omega

theorem physicalOptimum (ok : Fits xs) :
    Locked none xs (committed xs) (installed xs) ∧
    Competes xs (committed xs) (installed xs) (predict xs).risk ∧
    ∀ other u q, Locked none xs other u → Competes xs other u q → (predict xs).risk ≤ q := by
  refine ⟨(realPrefix xs).1,controlled ok,?_⟩
  intro other u q held cap
  apply Nat.le_of_not_gt
  intro low
  obtain ⟨x,small,worse⟩ := physicalCounter ok held low
  have good : Fits [x] := by simpa [Fits] using (show x.length ≤ 131072 by omega)
  obtain ⟨b,v,path,short⟩ := cap [x] good (by simp)
  exact (Nat.not_le_of_gt (worse b v path)) short

theorem physicalMaximum (ok : Fits xs) :
    ∃ x : Bytes, x.length ≤ 38 ∧
      (respond xs [x]).length = (frame (xs++[x])).length+(predict xs).risk := by
  obtain ⟨x,small,eq⟩ := realized none (jobs xs)
  have good : Fits [x] := by simpa [Fits] using (show x.length ≤ 131072 by omega)
  have both := appFits ok good
  have join : jobs (xs++[x]) = jobs xs ++ [job x] := List.map_append
  refine ⟨x,small,?_⟩
  rw [(response both (by simp) .rfc).2,forecast both,predicted,join]
  change 6+(predict xs).cost+value (installed xs) [job x] =
    6+value none (jobs xs++[job x])+(predict xs).risk
  change (predict xs).cost+value (installed xs) [job x] =
    value none (jobs xs++[job x])+(predict xs).risk at eq
  omega

end Robust

end RCompress.Zstd.Templates.Schedule
