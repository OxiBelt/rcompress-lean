import RCompress.Formats.Deflate.Learned.LearnedThreshold

namespace RCompress.Deflate.Learned
open LZ Wave Wave.Joint

theorem settle (b : Model) (r : Request) (xs : List (Row Unit Unit)) :
    Joint.finish (guardTariff b r) (xs.filter (belowLimit (Reprice.hard r.source))) =
      supported b r (Joint.finish (b.tariff r) xs) := by
  change Joint.finish (b.tariff r) _ =
    (Joint.finish (b.tariff r) _).filter (finalLimit (b.ceiling r))
  rw [Joint.finish,Joint.finish,Preference.Down.prune (final_closed _ _ _),
    List.filterMap_filter,List.filter_filterMap]
  apply congrArg (Solution.order Unit Unit).prune
  apply congrArg (fun f => xs.filterMap f)
  funext x
  have code : Joint.close (b.tariff r) x =
      some ⟨x.tokens,x.code,(x.code.bits+b.fixed,x.back.price)⟩ := rfl
  rw [code,Option.filter_some]
  simp only [belowLimit,finalLimit,Model.ceiling,Nat.add_lt_add_iff_right]
  rfl

theorem rows (b : Model) {r : Request} (wide : 0 < r.width)
    {i : Nat} (after : r.history.length ≤ i) :
    Joint.initial (guardTariff b r) r.work.restricted r.width r.work.cap i =
      (Joint.initial (b.tariff r) r.work.restricted r.width r.work.cap i).filter
        (belowLimit (Reprice.hard r.source)) := by
  rw [Joint.initial_eq,Joint.initial_eq,b.same_rows wide after]
  apply List.filter_congr
  intro x hit
  have ok := Joint.tree_ok (b.tariff r) r.work.restricted wide r.work.cap
    (i := i) (fuel := r.work.restricted.input.size+1) (by omega)
  exact b.certified r _ after _ (ok.valid x hit)

theorem unchanged (b : Model) {r : Request} (wide : 0 < r.width) :
    early b r = baseline b r := by
  rw [early,baseline,r.work.eq,r.work.eq,Joint.search,Joint.search]
  change Joint.finish _ (Joint.initial _ _ r.width r.work.cap r.history.length) = _
  rw [rows b wide (Nat.le_refl _)]
  exact settle b r _

end RCompress.Deflate.Learned
