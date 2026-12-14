import RCompress.Formats.Brotli.SuffixReplay
import RCompress.Formats.Brotli.BrotliPatch
import RCompress.Algorithms.BudgetRecord

namespace RCompress.Brotli.Retention
open Wire Resize

structure Report where
  source : Window
  budget : Budget
  leading : Nat
  deriving Repr

def Certificate (t : ContextTables) (d : Sources) (shared : Bool) (xs out : Bytes)
    (p : Report) :=
  p.source.Valid shared ∧ ∃ h bs ss cut,
    Tracked (environment t d p.source) p.source.wire.length {} h bs ss cut ∧
    out = h.bytes.toList ∧ xs = pack (p.source.wire++bs) ∧
    p.budget = summary p.source.size d.lz.size ss ∧ p.leading = FirstPad.split cut bs

def Report.Admits (p : Report) (d : Sources) (shared : Bool) (w : Window) (k : Nat) :=
  w.Valid shared ∧ w.large = p.source.large ∧ k ≤ d.lz.size ∧
    p.budget.Fits p.source.size d.lz.size w.size k

instance (p : Report) (d : Sources) (shared : Bool) (w : Window) (k : Nat) :
    Decidable (p.Admits d shared w k) := by
  unfold Report.Admits Window.Valid
  infer_instance

def Report.annotate (p : Report) (xs : Bytes) (w : Window) (lanes : Nat) :=
  (FirstPad.advise xs.toArray p.source.wire.length p.leading w.wire lanes).apply xs.toArray

def Report.price (p : Report) (xs : Bytes) (w : Window) :=
  FirstPad.extent w.wire.length p.leading +
    (xs.length-FirstPad.extent p.source.wire.length p.leading)

variable {t : ContextTables} {d : Sources} {shared : Bool} {xs out : Bytes}
  {p : Report} {w : Window} {k : Nat}

theorem Certificate.initial (cert : Certificate t d shared xs out p) : Stream t d shared xs out := by
  obtain ⟨win,_,_,_,_,run,eq,rfl,_,_⟩ := cert
  exact ⟨_,_,_,_,Resize.header win,run.erase,eq,unpack_pack _⟩

theorem Certificate.target (cert : Certificate t d shared xs out p)
    (ok : p.Admits d shared w k) (lanes : Nat) :
    Stream t (restrictSources d k) shared (p.annotate xs w lanes) out ∧
    (p.annotate xs w lanes).length = p.price xs w := by
  obtain ⟨_,h,body,sites,cut,run,eq,rfl,budget,mark⟩ := cert
  obtain ⟨valid,mode,len,same⟩ := ok
  rw [budget,summarize] at same
  have stable : Preserves p.source.size d.lz.size w.size k sites :=
    Retention.exact.mpr ⟨len,same⟩
  have next := replay run stable w.wire.length
  have adjusted : change (environment t d p.source) w.size k =
      environment t (restrictSources d k) w := by simp [change,environment,mode]
  rw [adjusted] at next
  have fit := run.fit
  simp only [Report.annotate,Report.price,mark,FirstPad.emit,FirstPad.result fit]
  exact ⟨⟨_,_,_,_,Resize.header valid,next.erase,eq,unpack_pack _⟩,
    FirstPad.price fit w.wire⟩

end RCompress.Brotli.Retention
