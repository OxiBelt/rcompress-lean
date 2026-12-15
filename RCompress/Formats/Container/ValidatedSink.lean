import RCompress.Formats.Container.LayoutRefusal

namespace RCompress.Container.Stream.Sink

variable {σ α : Type}

def checked (p : Profile) (h : Sink σ α) : Sink (LayoutState × σ) α where
  beginFrame flags := (h.beginFrame flags).map (LayoutState.start p flags,·)
  push s x := do
    let a ← LayoutState.attempt p s.1 x
    let u ← h.push s.2 x
    return (a,u)
  close size s := if LayoutState.accept size s.1 then h.close size s.2 else none

theorem lockstep (p : Profile) (h : Sink σ α) (xs : List Located)
    (a : LayoutState) (u : σ) :
    xs.foldlM (h.checked p).push (a,u) =
      (xs.foldlM (LayoutState.attempt p) a).bind fun b =>
        (xs.foldlM h.push u).map (b,·) := by
  induction xs generalizing a u with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldlM_cons,List.foldlM_cons,List.foldlM_cons]
    cases gate : LayoutState.attempt p a x with
    | none => simp [checked,gate]
    | some b =>
      cases pushed : h.push u x with
      | none =>
        cases lag : xs.foldlM (LayoutState.attempt p) b <;> simp [checked,gate,pushed,lag]
      | some t =>
        change ((LayoutState.attempt p a x).bind
          (fun z => (h.push u x).bind fun y => some (z,y))).bind _ = _
        simp only [gate,pushed,Option.bind_eq_bind,Option.bind_some]
        exact ih b t

end RCompress.Container.Stream.Sink

namespace RCompress.Container.Stream.Sink

variable {σ α : Type}

theorem combined (p : Profile) (h : Sink σ α) (f : Frame) :
    (h.checked p).process f =
      ((LayoutState.early p).process f).bind (fun _ => h.process f) := by
  rw [process]
  cases init : h.beginFrame f.flags with
  | none =>
    have refuse : h.process f = none := by simp [process,init]
    cases (LayoutState.early p).process f <;> simp [checked,init,refuse]
  | some u =>
    have beginHit : (h.checked p).beginFrame f.flags = some (LayoutState.start p f.flags,u) :=
      by simp [checked,init]
    rw [beginHit,Option.bind_eq_bind,Option.bind_some,lockstep]
    cases endOk : f.entries.foldlM (LayoutState.attempt p) (LayoutState.start p f.flags) with
    | none => simp [process,LayoutState.early,LayoutState.validator,endOk]
    | some finalState =>
      cases consumer : f.entries.foldlM h.push u with
      | none =>
        cases yes : LayoutState.accept f.size finalState <;>
          simp [process,LayoutState.early,LayoutState.validator,endOk,yes,init,consumer]
      | some t =>
        cases yes : LayoutState.accept f.size finalState <;>
          simp [process,LayoutState.early,LayoutState.validator,endOk,yes,init,consumer,checked]

theorem inspect (p : Profile) (h : Sink σ α) (parts : List Bytes) :
    (h.checked p).packets full parts = (Container.inspect p parts.flatten).bind h.process := by
  rw [run,Container.inspect]
  cases parse : Frame.parse parts.flatten with
  | none => rfl
  | some f =>
    rw [Option.bind_some,combined,LayoutState.transfer,
      LayoutState.check_frame p (Frame.parse_iff.mp parse)]
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases checkLayout p f.flags f.entries parts.flatten.length <;> rfl

end RCompress.Container.Stream.Sink

namespace RCompress.Container.Stream.Sink

variable {σ α : Type}

theorem limited (p : Profile) (h : Sink σ α) (parts : List Bytes) (cap : Nat) :
    (h.checked p).packets cap parts = (Container.inspect p parts.flatten).bind fun f =>
      if allowed cap f then h.process f else none := by
  rw [packet_eq,Container.inspect]
  cases parse : Frame.parse parts.flatten with
  | none => rfl
  | some f =>
    simp only [Option.bind_eq_bind,Option.bind_some,combined,LayoutState.transfer,
      LayoutState.check_frame p (Frame.parse_iff.mp parse)]
    cases checkLayout p f.flags f.entries parts.flatten.length <;> simp

theorem collecting (p : Profile) (parts : List Bytes) :
    (collect.checked p).packets full parts = Container.inspect p parts.flatten := by
  rw [inspect]
  cases Container.inspect p parts.flatten with
  | none => rfl
  | some f => exact collect_eq f

theorem result (h : Sink σ α) (p : Profile) {a : α} {parts : List Bytes} :
    (h.checked p).packets full parts = some a ↔
      ∃ f, Structure p f parts.flatten ∧ h.process f = some a := by
  simp only [inspect,Option.bind_eq_some_iff,inspect_iff]

end RCompress.Container.Stream.Sink
