import RCompress.Formats.Zstd.Catalogue.Relabel.CheckedRewrite

namespace RCompress.Zstd.Catalogue.Relabel

/-- Fast path for already validated, exactly delimited frames. -/
def trusted (p q : Policy) (id : Nat) (xs : Bytes) : Option Bytes := do
  let (h,tail) ← peel xs
  if id < 2^32 ∧ h.meaning.window ≤ q.maxWindow ∧ compatible p q h.dict id then
    some ((retag h id).bytes ++ tail)
  else none

theorem shortcut {p : Policy} {xs x : Bytes} {h : Header} {bs : List Block}
    {cs : Option Nat} {k : Nat} (wire : FrameSpec (.standard h bs cs) xs)
    (decoded : FrameOutput p (.standard h bs cs) x) (credit : x.length ≤ k)
    (q : Policy) (id : Nat) :
    trusted p q id xs = checked p q k id xs := by
  have parsed := whole.mpr wire
  have ok := (frame_exact p ..).mpr ⟨decoded,credit⟩
  obtain ⟨r,valid,head,tail,rest⟩ : ∃ r : RawHeader, r.Valid ∧ r.meaning = h ∧
      ∃ tail, xs = r.bytes ++ tail := by
    cases wire with
    | @standard _ _ _ hdr body tr spec =>
      obtain ⟨r,yes,rfl,rfl⟩ := header_shape.mp spec
      exact ⟨r,yes,rfl,body++tr,List.append_assoc ..⟩
  have prefixEq := peelIff.mpr ⟨valid,rest⟩
  subst h
  simp only [trusted,checked,preflight,patch,parsed,ok,prefixEq,Option.bind_eq_bind,
    Option.bind_some,Option.pure_def]
  have same : r.meaning.dictionary = r.dict := rfl
  rw [same]
  by_cases cap : id < 2^32 <;> simp [cap]
  split <;> rfl

theorem trustedCost {p q : Policy} {id : Nat} {xs ys : Bytes}
    (got : trusted p q id xs = some ys) :
    ∃ h : RawHeader, ∃ tail, peel xs = some (h,tail) ∧
      ys = (retag h id).bytes ++ tail ∧ h.bytes.length ≤ 18 ∧
      ys.length + h.desc.dictBytes = xs.length + charge id := by
  obtain ⟨⟨h,tail⟩,found,result⟩ := Option.bind_eq_some_iff.mp got
  dsimp only at result
  split at result
  · cases result
    refine ⟨h,tail,found,rfl,h.size_range.2,?_⟩
    have eq := difference h id
    rw [(peelIff.mp found).2,List.length_append,List.length_append]
    omega
  · contradiction

end RCompress.Zstd.Catalogue.Relabel
