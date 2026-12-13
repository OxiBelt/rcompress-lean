import RCompress.Checksum.Endpoint

namespace RCompress.LZ

variable {α : Type} {f : Bytes → α} {mode : Restore α} {op : Updates α}
    {p : Limits} {h out : Bytes} {n : Nat} {t : Token}

theorem Preserves.fewer (law : Preserves op f) (ok : mode.Valid f) (step : Step p h t out)
    (pos : 0 < n) (fit : n ≤ t.size) (get : Nat → α)
    (saved : ∀ i ∈ (Query.mk h.length t n).needs mode.width, get i = f (h.take i)) :
    (Query.mk h.length t n).evaluate op mode get = f (h++out.take n) := by
  cases t with
  | lit b => exact law.query step pos fit get saved
  | copy d len =>
    have a : d ≤ h.length := step.2.2.2.1
    have b : 0 < d := step.2.2.1
    have short : n ≤ out.length := by rwa [step.size]
    have left : get (h.length-d) = f (h.take (h.length-d)) :=
      saved _ (by simp only [Query.needs];split <;> simp)
    have right : get h.length = f h := by
      have e := saved h.length (by simp only [Query.needs];split <;> simp)
      rwa [List.take_length] at e
    simp only [Query.evaluate,left,right]
    rw [← law.interval step.2.2 short]
    by_cases zero : n%d = 0
    · simp only [zero,↓reduceIte,Nat.add_zero]
    · by_cases few : d ≤ mode.width
      · simp only [zero,few,↓reduceIte,Restore.interval ok a few
          (Nat.pos_of_ne_zero zero) (Nat.mod_lt n b)]
      · have e := saved (h.length-d+n%d) (by simp [Query.needs,zero,few])
        simp only [zero,few,↓reduceIte,e]

theorem Step.ordered (ok : Step p h t out) (width : Nat) :
    ((Query.mk h.length t n).needs width).Nodup := by
  cases t with
  | lit => simp [Query.needs]
  | copy d m =>
    have a : d ≤ h.length := ok.2.2.2.1
    have b := Nat.mod_lt n ok.2.2.1
    simp only [Query.needs]
    split <;> simp <;> omega

theorem Step.address (ok : Step p h t out) {j width : Nat}
    (mem : j ∈ (Query.mk h.length t n).needs width) :
    h.length-p.window ≤ j ∧ j ≤ h.length := by
  refine ⟨?_,ok.source (Query.sub _ _ mem)⟩
  have old := Query.sub _ _ mem
  cases t with
  | lit => simp [Query.sources] at old;omega
  | copy d m =>
    have room := ok.1.1
    simp [Query.sources] at old;omega

end RCompress.LZ
