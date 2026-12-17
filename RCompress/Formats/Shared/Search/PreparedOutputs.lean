import RCompress.Formats.Shared.Search.DictionaryEncoder
import RCompress.Formats.Brotli.Reference.ActualFiles

namespace RCompress.Shared.Search
open Brotli Brotli.Scalars

namespace Length

open Brotli.Singleton
open Brotli.Singleton.Boundary.Example

theorem compulsory (s : Standard) (large : Bool) (rule : Policy) :
    writeFile rule s large (data true).put wanted = some (late true) := by
  have valid := fileValid true large
  have live := need s large
  obtain ⟨a,found⟩ := Option.isSome_iff_exists.mp
    ((success valid rule s wanted).mpr ⟨_,_,live.toSourceHit⟩)
  have ref := (chosen valid found).1
  obtain ⟨base,id⟩ := uniqueHit ref
  refine used.mpr ⟨data true,wire true large,written.mpr ⟨by decide,a,found,?_⟩⟩
  rw [base,id]
  exact (lateWire true).symm

theorem requiredBudget (s : Standard) (large : Bool) (rule : Policy) :
    writeFile rule s large (data true).put wanted = some (late true) ∧
    (late true).length = 14 ∧
    ∀ k, Shared.decompress s large (data true).put k (late true) =
       if 3 ≤ k then some wanted else none := by
  have got := compulsory s large rule
  exact ⟨got,rfl,(fileResult got).2.2.2⟩

theorem repeatedSaving (s : Standard) (large : Bool) (rule : Policy) :
    ∃ coded, writeFile rule s large (data false).put special = some coded ∧
      coded.length+2 ≤ (late false).length := by
  have old := Brotli.Singleton.Boundary.Example.earlier s large
  have hit : Admits s large (data false).put special
      (Singleton.encode (data false) 4 32767 special.length) :=
    ⟨_,wire false large,_,_,(optimalAt old (by decide)).1⟩
  obtain ⟨coded,found⟩ := Option.isSome_iff_exists.mp
    ((fileDomain rule s large _ _).mpr ⟨_,hit⟩)
  have le := (fileResult found).2.2.1 _ hit
  rw [earlyWire] at le
  refine ⟨_,found,?_⟩
  change coded.length ≤ 12 at le
  change coded.length+2 ≤ 14
  omega

end Length

end RCompress.Shared.Search
