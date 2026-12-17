import RCompress.Formats.Container.Profiles.ProfileMaskMinimum

namespace RCompress.Container.Profiles
open RCompress.Container.Stream

def diagnostic : Sink Monitor Verdict where
  beginFrame flags := some (begin flags)
  push m x := some (m.update x)
  close size m := some (verdict (tally size m))

theorem folded (m : Monitor) (xs : List Located) :
    xs.foldlM diagnostic.push m = some (xs.foldl Monitor.update m) := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldlM_cons,List.foldl_cons]
    exact ih _

theorem process (f : Frame) :
    diagnostic.process f = some (verdict (scores f)) := by
  rw [Sink.process]
  change (f.entries.foldlM diagnostic.push (begin f.flags)).bind _ = _
  rw [folded];rfl

def checkAll (cap : Nat) (parts : List Bytes) :=
  (diagnostic.packets cap parts).getD Verdict.neither

theorem complete (p : Profile) (cap : Nat) (parts : List Bytes) :
    (checkAll cap parts).allows p ↔
      ∃ f, Structure p f parts.flatten ∧ Admitted cap f.chunks := by
  rw [checkAll,Sink.packet_eq]
  cases raw : Frame.parse parts.flatten with
  | none =>
    simp [Verdict.allows,Structure,← Frame.parse_iff,raw]
  | some f =>
    have eq : ∀ g, Structure p g parts.flatten → g = f := by
      intro g ok
      exact Option.some.inj ((Frame.parse_iff.mpr ok.1).symm.trans raw)
    rw [Option.bind_some,process]
    split
    next allowed =>
      have wire := Frame.parse_iff.mp raw
      change (verdict (scores f)).allows p = true ↔ _
      rw [exactVerdict wire]
      exact ⟨fun h => ⟨_,h,Sink.permitted.mp allowed⟩,by rintro ⟨g,h,_⟩;rwa [← eq _ h]⟩
    next blocked =>
      have miss := mt Sink.permitted.mpr blocked
      constructor
      · intro impossible;contradiction
      · rintro ⟨g,h,yes⟩
        exact False.elim (miss (eq _ h ▸ yes))

end RCompress.Container.Profiles
