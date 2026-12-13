import RCompress.Experiments.PeakStream
import RCompress.Formats.Brotli.InsertBlock

namespace RCompress.Brotli.Limit.Peak.Offset
open Wire Uniform

def count (large : Bool) := if large then 130 else 66
def paramsFor (large : Bool) : Distances := ⟨0,0,large⟩
def mark (large : Bool) :=
  [false,false,false] ++ low 16 (count large-1) ++ [false]
def op (large : Bool) := fillCommand (count large)
def reset (large : Bool) := controls false ++ leaf 256 0 ++
  leaf 704 (tagOf (op large)) ++ leaf (paramsFor large).alphabet 0
def threeBooks (large : Bool) := Write.layout (paramsFor large)
  (.single 0) (.single (tagOf (op large))) (.single 0)
def first (large : Bool) := mark large ++ (reset large ++ tailOf (op large))
def base (large : Bool) := (startWindow large).wire ++ first large ++ finalHeader 50640

theorem offset (large : Bool) :
    (base large).length = if large then 111 else 95 := by
  cases large <;> rfl

theorem start (large : Bool) : header.accepts ⟨false,.coded (count large)⟩ (mark large) := by
  apply accept_of_run;cases large <;> rfl

theorem ready (large : Bool) :
    (coding large).accepts ({},threeBooks large) (reset large) := by
  apply accept_of_run;cases large <;> rfl

theorem zeros (large : Bool) (t : ContextTables) (x y : UInt8) (rev : Bytes) (n : Nat) :
    ∃ a z, (literals t (threeBooks large) {} x y rev n).run [] =
      some (⟨{},a,z,rev.reverse ++ List.replicate n 0⟩,[]) := by
  let b := Write.Book.singleton 256 0
  let xs : Bytes := List.replicate n 0
  have ok : ∀ i ∈ Write.symbols xs, b.Agrees (.single 0) i := by
    intro i h
    have e : i = 0 := by simp [Write.symbols,xs] at h;exact h.2
    subst i;exact ⟨rfl,rfl⟩
  obtain ⟨a,z,read⟩ := Write.read_as (paramsFor large) ok (.single (tagOf (op large))) (.single 0)
    t x y rev []
  have none : Write.emit b xs = [] := by simp [Write.emit,b,Write.Book.singleton]
  rw [none,List.nil_append,show xs.length = n by simp [xs]] at read
  exact ⟨a,z,read⟩

end RCompress.Brotli.Limit.Peak.Offset
