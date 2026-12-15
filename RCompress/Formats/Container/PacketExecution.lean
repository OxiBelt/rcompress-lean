import RCompress.Formats.Container.ValidatedSink
import RCompress.Formats.Container.Archive

namespace RCompress.Container.Stream
namespace Extraction

abbrev State := Machine × Nat

def step (p : Policy) (s : Brotli.Standard) (q : State) (a : Located) :=
  transition p s q.1 q.2 a.offset a.chunk.value

def deliver (z : State) : Option (Archive × Nat) :=
  if z.1.finished then some (z.1.exported,z.2) else none

def reader (p : Policy) (s : Brotli.Standard) (k : Nat) : Sink State (Archive × Nat) where
  beginFrame _ := some ({},k)
  push := step p s
  close _ := deliver

def driver (p : Policy) (s : Brotli.Standard) (k : Nat) :=
  (reader p s k).checked p.profile

def decode (p : Policy) (s : Brotli.Standard) (k cap : Nat) (parts : List Bytes) :=
  (driver p s k).packets cap parts

def archive (p : Policy) (s : Brotli.Standard) (k : Nat) (parts : List Bytes) :=
  (decode p s k full parts).map Prod.fst

theorem execute_eq (p : Policy) (s : Brotli.Standard) (m : Machine) (k : Nat)
    (cs : List Located) :
    cs.foldlM (step p s) (m,k) = execute p s m k cs := by
  induction cs generalizing m k with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldlM_cons,step,execute,Option.bind_eq_bind]
    cases transition p s m k x.offset x.chunk.value with
    | none => rfl
    | some q => exact ih _ _

theorem process (p : Policy) (s : Brotli.Standard) (k : Nat) (f : Frame) :
    (reader p s k).process f = (execute p s {} k f.entries).bind deliver := by
  change (f.entries.foldlM (step p s) ({},k)).bind deliver = _
  rw [execute_eq]

theorem exact (p : Policy) (s : Brotli.Standard) (k : Nat) (parts : List Bytes) :
    archive p s k parts = extract p s k parts.flatten := by
  rw [archive,decode,driver,Sink.inspect,extract]
  cases inspect p.profile parts.flatten with
  | none => rfl
  | some f =>
    simp only [Option.bind_eq_bind,Option.bind_some,process]
    cases execute p s {} k f.entries with
    | none => rfl
    | some q =>
      obtain ⟨m,j⟩ := q
      simp only [Option.bind_some,deliver]
      cases m.finished <;> rfl

end Extraction
end RCompress.Container.Stream

namespace RCompress.Container.Stream.Extraction

variable {p : Policy} {s : Brotli.Standard} {k cap j : Nat} {a : Archive}
  {parts : List Bytes}

theorem prescribed : archive p s k parts = some a ↔ Represents p s k parts.flatten a := by
  rw [exact,extract_iff]

theorem accepted : decode p s k cap parts = some (a,j) ↔
    ∃ f t, Structure p.profile f parts.flatten ∧ Admitted cap f.chunks ∧
      Run p s {} k f.entries t j ∧ t.Final ∧ t.exported = a := by
  rw [decode,driver,Sink.limited,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨f,h,ok⟩
    split at ok
    next allowed =>
      rw [process] at ok
      obtain ⟨⟨m,i⟩,steps,eq⟩ := Option.bind_eq_some_iff.mp ok
      rw [deliver] at eq
      split at eq
      next done =>
        cases eq
        exact ⟨f,m,inspect_iff.mp h,Sink.permitted.mp allowed,
          execute_iff.mp steps,Machine.finished_iff.mp done,rfl⟩
      next => contradiction
    next => contradiction
  · rintro ⟨f,t,structureOk,fit,run,done,rfl⟩
    refine ⟨_,inspect_iff.mpr structureOk,?_⟩
    rw [ite_eq_left (Sink.permitted.mpr fit),process,execute_iff.mpr run,Option.bind_some]
    simp [deliver,Machine.finished_iff.mpr done]

theorem limit_safe (hit : decode p s k cap parts = some (a,j)) :
    Represents p s k parts.flatten a ∧ a.volume ≤ k ∧ a.visible.flatten.length ≤ k := by
  obtain ⟨f,t,wire,_,steps,done,out⟩ := accepted.mp hit
  have legal : Represents p s k parts.flatten a := ⟨f,t,j,wire,steps,done,out⟩
  exact ⟨legal,legal.limit⟩

theorem append (p : Policy) (s : Brotli.Standard) (k : Nat) (one two : List Bytes) :
    archive p s k (one++two) = extract p s k (one.flatten++two.flatten) := by
  rw [exact,List.flatten_append]

end RCompress.Container.Stream.Extraction
