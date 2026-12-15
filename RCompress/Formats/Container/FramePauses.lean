import RCompress.Formats.Container.PacketExecution

namespace RCompress.Container.Stream.Sink
open Wire

variable {σ α : Type}

def offer (p : Sink σ α) (cap : Nat) (xs : Bytes) :=
  (p.consumer cap).offer (.header Frame.signature) xs

def paused (p : Sink σ α) (cap : Nat) (parts : List Bytes) :=
  (p.consumer cap).many (.header Frame.signature) parts

theorem paused_eq (p : Sink σ α) (cap : Nat) (parts : List Bytes) :
    p.paused cap parts = p.offer cap parts.flatten :=
  Consumer.packets ..

/-- Observe the private state at a chunk boundary. This diagnostic
    close deliberately skips the consumer's final semantic checks. -/
def cursor (p : Sink σ α) : Sink σ (Cursor σ) :=
  ⟨p.beginFrame,p.push,fun pos x => some (pos,x)⟩

theorem observe_iff (p : Sink σ α) (cap : Nat) (xs : Bytes) (i : Nat) (s : σ) :
    p.offer cap xs = some (.words (.boundary (i,s))) ↔
      p.cursor.packets cap [xs] = some (i,s) := by
  rw [packets,Consumer.regroup]
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,Consumer.finish]
  change p.offer cap xs = _ ↔
    (p.offer cap xs).bind (p.cursor.consumer cap).close = _
  cases p.offer cap xs with
  | none => simp
  | some z =>
    cases z with
    | header => exact iff_of_false (by simp) (by intro h;contradiction)
    | words q =>
      cases q with
      | inside => exact iff_of_false (by simp) (by intro h;contradiction)
      | boundary x =>
        obtain ⟨pos,k⟩ := x
        change _ ↔ some (pos,k) = some (i,s)
        simp

end RCompress.Container.Stream.Sink

namespace RCompress.Container.Stream.Sink

variable {σ α : Type} {p : Sink σ α} {xs : Bytes} {cap i : Nat} {s : σ}

def Delivered (p : Sink σ α) (cap : Nat) (xs : Bytes) (u : Cursor σ) :=
  u.1 = xs.length ∧ ∃ f : Frame, ∃ a, f.WireWord xs ∧ Admitted cap f.chunks ∧
    p.beginFrame f.flags = some a ∧ f.entries.foldlM p.push a = some u.2

theorem boundary :
    p.offer cap xs = some (.words (.boundary (i,s))) ↔ Delivered p cap xs (i,s) := by
  rw [observe_iff,packets_iff]
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
  constructor
  · rintro ⟨f,wire,ok,out⟩
    obtain ⟨a,b,init,run,last⟩ := process_iff.mp out
    change some (f.size,b) = some (i,s) at last
    cases last
    exact ⟨wire.size_eq,_,_,wire,ok,init,by rw [Frame.entries,offsets_eq];exact run⟩
  · rintro ⟨pos,f,a,wire,ok,init,steps⟩
    refine ⟨f,wire,ok,process_iff.mpr ⟨a,s,init,?_,?_⟩⟩
    · change (locate 5 f.chunks).foldlM p.push a = some s
      simpa only [Frame.entries,offsets_eq] using steps
    · change some (f.size,s) = some (i,s)
      change i = xs.length at pos
      rw [wire.size_eq,pos]

theorem boundary_packets {parts : List Bytes} {u : Cursor σ} :
    p.paused cap parts = some (.words (.boundary u)) ↔ Delivered p cap parts.flatten u := by
  obtain ⟨i,a⟩ := u
  rw [paused_eq,boundary]

end RCompress.Container.Stream.Sink

namespace RCompress.Container.Stream.Sink
open Wire

theorem commit {σ α : Type} {p : Sink σ α} {cap i : Nat} {xs : Bytes} {s : σ}
    (ok : Delivered p cap xs (i,s)) :
    p.packets cap [xs] = p.close i s := by
  rw [packets,Consumer.regroup]
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,Consumer.finish]
  change (p.offer cap xs).bind _ = _
  rw [boundary.mpr ok]
  rfl

def headerOnly : Bytes := Frame.signature ++ [0]

theorem incomplete (p : Profile) (cap : Nat) :
    let sink := LayoutState.validator p
    let z := LayoutState.start p 0
    sink.offer cap headerOnly = some (.words (.boundary (5,z))) ∧
      sink.packets cap [headerOnly] = none := by
  have pending : Delivered (LayoutState.validator p) cap headerOnly (5,LayoutState.start p 0) := by
    have wire : Frame.WireWord ⟨0,[]⟩ headerOnly := ⟨by decide,[],.nil,rfl⟩
    exact ⟨rfl,_,_,wire,by simp [Admitted],rfl,rfl⟩
  refine ⟨boundary.mpr pending,?_⟩
  rw [commit pending]
  cases p with
  | mk c pad => cases c <;> rfl

end RCompress.Container.Stream.Sink
