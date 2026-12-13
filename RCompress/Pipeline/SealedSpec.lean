import RCompress.Pipeline.Sealed
import RCompress.Pipeline.Prelude

namespace RCompress.Envelope
open Deflate Wire LZ

variable {σ α τ : Type} {k n : Nat} {xs h out tail : Bytes}

theorem raw_iff {c : Streaming.Config} :
    Streaming.run c h k xs = .done out n tail ↔
      readStream c.rule c.window h k xs = some (out,tail) ∧ n = k-out.length := by
  rw [← Streaming.same]
  have credit {a : Bytes} {left : Nat} {r : Bytes}
      (got : Streaming.run c h k xs = .done a left r) : left = k-a.length := by
    have le := ((Streaming.start_ok c h k).done got).1
    change a.length + left = k at le
    omega
  cases hit : Streaming.run c h k xs with
  | error | more => simp [Flow.Reply.extract]
  | done a left r =>
    have bound := credit hit
    simp [Flow.Reply.extract]
    grind

theorem Body.result_iff {p : Seal τ} {c : Streaming.Config} :
    (Body.feed p (Body.init p c h k) xs).extract = some (out,n,tail) ↔
      ∃ rest, Streaming.run c h k xs = .done out n rest ∧
        rest = p.trailer (p.update p.init out) ++ tail := by
  change (Body.deliver p c p.init (Streaming.run c h k xs)).extract = _ ↔ _
  cases Streaming.run c h k xs with
  | error | more => simp [Body.deliver,Result.extract]
  | done data left suffix =>
    rw [Body.deliver,Body.checked]
    simp;grind

theorem Body.exact {p : Seal τ} {c : Streaming.Config} :
    (Body.feed p (Body.init p c h k) xs).extract = some (out,n,tail) ↔
      out.length ≤ k ∧ n = k-out.length ∧
      ∃ payload, Deflate.Stream c.rule c.window h out payload ∧
        xs = payload ++ p.trailer (p.update p.init out) ++ tail := by
  rw [Body.result_iff]
  constructor
  · rintro ⟨rest,hit,rfl⟩
    obtain ⟨read,rfl⟩ := raw_iff.mp hit
    obtain ⟨le,payload,valid,eq⟩ := stream_iff.mp read
    exact ⟨le,rfl,payload,valid,by rwa [List.append_assoc]⟩
  · rintro ⟨le,rfl,payload,valid,rfl⟩
    exact ⟨_,raw_iff.mpr ⟨stream_iff.mpr ⟨le,payload,valid,List.append_assoc ..⟩,rfl⟩,rfl⟩

structure Wrapper (σ α τ : Type) where
  header : Scanner σ α
  params : α → Streaming.Config
  history : α → Bytes
  integrity : Seal τ

namespace Wrapper

def machine (w : Wrapper σ α τ) : Setup σ α (Body τ) where
  header := w.header
  body := Body.processor w.integrity
  enter x k := Body.init w.integrity (w.params x) (w.history x) k
  ready x k := Body.initial w.integrity (w.params x) (w.history x) k

def run (w : Wrapper σ α τ) (k : Nat) (chunks : List Bytes) :=
  w.machine.processor.consume (w.machine.initial k) chunks

def read (w : Wrapper σ α τ) (k : Nat) (xs : Bytes) :=
  (w.machine.feed (w.machine.initial k) xs).extract

theorem composed (w : Wrapper σ α τ) (k : Nat) (chunks : List Bytes) :
    (w.run k chunks).extract = w.read k chunks.flatten :=
  Processor.complete (w.machine.started k) chunks

theorem exact {w : Wrapper σ α τ} :
    w.read k xs = some (out,n,tail) ↔ out.length ≤ k ∧ n = k-out.length ∧
      ∃ param rest payload, w.header.read xs = some (param,rest) ∧
        Deflate.Stream (w.params param).rule (w.params param).window (w.history param) out payload ∧
        rest = payload ++ w.integrity.trailer (w.integrity.update w.integrity.init out) ++ tail := by
  rw [read,Setup.whole,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨param,r⟩,head,hit⟩
    obtain ⟨le,left,data,valid,eq⟩ :=
      (Body.exact (p := w.integrity) (c := w.params param) (h := w.history param)
        (xs := r) (k := k)).mp hit
    exact ⟨le,left,param,r,data,head,valid,eq⟩
  · rintro ⟨le,left,param,r,data,head,valid,eq⟩
    exact ⟨(param,r),head,(Body.exact (p := w.integrity) (c := w.params param)
      (h := w.history param) (k := k) (xs := r)).mpr ⟨le,left,data,valid,eq⟩⟩

end Wrapper
end RCompress.Envelope
