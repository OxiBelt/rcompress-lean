import RCompress.Formats.Zstd.Catalogue.Relabel.ParsedEnvelope
import RCompress.Formats.Zstd.Catalogue.Relabel.ShortestField
import RCompress.Formats.Zstd.Dict.DictId

namespace RCompress.Zstd.Catalogue.Relabel

def patch (id : Nat) (xs : Bytes) : Option Bytes := do
  if id < 2^32 then
    let (r,tail) ← peel xs
    return (retag r id).bytes ++ tail
  else none

theorem patchIff {xs ys : Bytes} {id : Nat} :
    patch id xs = some ys ↔ id < 2^32 ∧ ∃ r : RawHeader, ∃ tail,
      r.Valid ∧ xs = r.bytes ++ tail ∧ ys = (retag r id).bytes ++ tail := by
  rw [patch]
  split
  next cap =>
    simp only [cap,true_and,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      peelIff,Option.pure_def,Option.some.injEq]
    grind
  next high => simp [high]

theorem replacePrefix {r : RawHeader} {id : Nat}
    (old : r.Valid) (small : id < 2^32) (x : Bytes) :
    patch id (r.bytes++x) = some ((retag r id).bytes++x) :=
  patchIff.mpr ⟨small,r,x,old,rfl,rfl⟩

theorem reframe {h : Header} {bs : List Block} {cs : Option Nat} {xs : Bytes} {id : Nat}
    (spec : FrameSpec (.standard h bs cs) xs) (small : id < 2^32) :
    ∃ ys, patch id xs = some ys ∧ FrameSpec (.standard (rename h id) bs cs) ys ∧
      ys.length + Dict.price h.dictionary ≤ xs.length + charge id := by
  cases spec with
  | @standard head blocks digest hdr data tr header body trailer =>
    obtain ⟨r,ok,rfl,rfl⟩ := header_shape.mp header
    let next := retag r id
    have changed : HeaderSpec (rename r.meaning id) next.bytes :=
      header_shape.mpr ⟨next,valid ok small,rfl,rfl⟩
    refine ⟨next.bytes++data++tr,?_,.standard changed body trailer,?_⟩
    · rw [List.append_assoc,List.append_assoc next.bytes]
      exact replacePrefix ok small _
    · have price := Dict.idMinimum ok
      have save := difference r id
      change (next.bytes++data++tr).length + Dict.price r.dict ≤ _
      unfold next
      simp only [List.length_append]
      omega

end RCompress.Zstd.Catalogue.Relabel
