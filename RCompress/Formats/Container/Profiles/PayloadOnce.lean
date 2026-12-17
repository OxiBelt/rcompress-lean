import RCompress.Formats.Container.Profiles.FourLayouts
import RCompress.Formats.Container.ValidatedSink

namespace RCompress.Container.Profiles
open RCompress.Container.Stream

variable {σ α : Type}

def finish (q : Verdict) (out : Option α) : Option (Verdict × α) :=
  if q = .neither then none else out.map (q,·)

def share (h : Sink σ α) : Sink (Monitor × σ) (Verdict × α) where
  beginFrame flags := (h.beginFrame flags).map (begin flags,·)
  push z x := (h.push z.2 x).map (z.1.update x,·)
  close size z := finish (verdict (tally size z.1)) (h.close size z.2)

def select (p : Profile) (reply : Option (Verdict × α)) : Option α := do
  let (q,x) ← reply
  if q.allows p then some x else none

theorem chooseResult (p : Profile) (q : Verdict) (o : Option α) :
    select p (finish q o) = if q.allows p then o else none := by
  by_cases ne : q = .neither
  · simp [select,finish,ne,Verdict.allows]
  · cases o <;> simp [select,finish,ne]

theorem together (h : Sink σ α) (m : Monitor) (z : σ) (xs : List Located) :
    xs.foldlM (share h).push (m,z) =
      (xs.foldlM h.push z).map (xs.foldl Monitor.update m,·) := by
  induction xs generalizing m z with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldlM_cons,List.foldlM_cons,List.foldl_cons]
    cases step : h.push z x with
    | none => simp [share,step]
    | some u =>
      change (((h.push z x).map (m.update x,·)).bind _) = _
      simp only [step,Option.map_some,Option.bind_eq_bind,Option.bind_some]
      exact ih _ _

theorem single (h : Sink σ α) (f : Frame) :
    (share h).process f = finish (verdict (scores f)) (h.process f) := by
  rw [Sink.process,Sink.process]
  cases initial : h.beginFrame f.flags with
  | none => simp [share,initial,finish]
  | some z =>
    have ok : (share h).beginFrame f.flags = some (begin f.flags,z) := by simp [share,initial]
    simp only [ok,Option.bind_eq_bind,Option.bind_some,together]
    cases steps : f.entries.foldlM h.push z with
    | none => simp [finish]
    | some t => rfl

theorem projectPackets (h : Sink σ α) (p : Profile) (cap : Nat) (parts : List Bytes) :
    select p ((share h).packets cap parts) = (h.checked p).packets cap parts := by
  rw [Sink.packet_eq,Sink.limited,Container.inspect]
  cases parse : Frame.parse parts.flatten with
  | none => rfl
  | some f =>
    have same := Bool.eq_iff_iff.mpr ((exactVerdict (Frame.parse_iff.mp parse) p).trans
      (by rw [Structure,and_iff_right (Frame.parse_iff.mp parse),layout_iff]))
    rw [Option.bind_some,Option.bind_eq_bind,Option.bind_some,single]
    by_cases fits : Sink.allowed cap f
    · rw [ite_eq_left fits,chooseResult,same]
      split <;> simp [fits]
    · rw [ite_eq_right fits]
      split <;> simp [fits,select]

end RCompress.Container.Profiles
