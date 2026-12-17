import RCompress.Formats.Container.Profiles.PayloadOnce
import RCompress.Formats.Container.Profiles.PermanentRefusal

namespace RCompress.Container.Profiles
open RCompress.Container.Stream

variable {σ α : Type}

def guarded (h : Sink σ α) : Sink (Monitor × σ) (Verdict × α) :=
  {share h with
    push := fun z x =>
      let m := z.1.update x
      if (blocked m) then none else (h.push z.2 x).map (m,·)}

def finishFrom {τ β : Type} (h : Sink τ β) (size : Nat) (z : τ) (xs : List Located) :=
  (xs.foldlM h.push z).bind (h.close size)

theorem deadSuffix (h : Sink σ α) (size : Nat) (z : σ) {m : Monitor}
    (dead : blocked m) (xs : List Located) :
    finishFrom (share h) size (m,z) xs = none := by
  rw [finishFrom,together]
  cases xs.foldlM h.push z with
  | none => rfl
  | some s =>
    have deny := noLayout (permanent dead xs) size
    simp [share,finish,deny]

theorem guardEq (h : Sink σ α) (size : Nat) (z : σ) (m : Monitor)
    (xs : List Located) :
    finishFrom (guarded h) size (m,z) xs = finishFrom (share h) size (m,z) xs := by
  induction xs generalizing m z with
  | nil => rfl
  | cons a xs ih =>
    cases pushed : h.push z a with
    | none => simp [finishFrom,List.foldlM_cons,guarded,share,pushed]
    | some y =>
      by_cases stop : blocked (m.update a)
      · have gone := deadSuffix h size y stop xs
        simp only [finishFrom,List.foldlM_cons,guarded,share,pushed,stop,↓reduceIte,Option.map_some,
          Option.bind_eq_bind,Option.bind_none,Option.bind_some]
        exact gone.symm
      · simp only [finishFrom,List.foldlM_cons,guarded,share,pushed,stop,Option.map_some,
          Option.bind_eq_bind,Option.bind_some]
        exact ih _ _

theorem samePackets (h : Sink σ α) (cap : Nat) (parts : List Bytes) :
    (guarded h).packets cap parts = (share h).packets cap parts := by
  have applyEq (f : Frame) : (guarded h).process f = (share h).process f := by
    rw [Sink.process,Sink.process]
    cases found : h.beginFrame f.flags with
    | none => simp [guarded,share,found]
    | some z =>
      have start : (share h).beginFrame f.flags = some (begin f.flags,z) := by simp [share,found]
      have start' : (guarded h).beginFrame f.flags = some (begin f.flags,z) := start
      rw [start,start']
      exact guardEq _ _ _ _ _
  simp only [Sink.packet_eq,applyEq]

end RCompress.Container.Profiles
