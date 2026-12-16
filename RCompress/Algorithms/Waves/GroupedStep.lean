import RCompress.Algorithms.Waves.PreferenceSelect
import RCompress.Algorithms.Waves.DirectSearch

namespace RCompress.LZ.Wave.Joint.Grouped
open Direct
variable {σ τ : Type} [DecidableEq σ]

def key (h : σ → UInt64) : (Row.order σ τ).Key where
  code x := h x.code.state
  compatible := fun le => congrArg h le.1

def step (h : σ → UInt64) (cut : Nat) (g : Tariff σ τ) (a : Graph)
    (w cap i : Nat) (read : Lookup σ τ) :=
  if i < a.input.size then
    (key h).adaptive cut (expand g a w cap i read)
  else [Row.empty g]

theorem equal (h : σ → UInt64) (cut : Nat) (g : Tariff σ τ) (a : Graph)
    (w cap i : Nat) (read : Lookup σ τ) :
    step h cut g a w cap i read = Joint.step g a w cap i read := by
  rw [step,Joint.step,Preference.Key.adaptive_eq]

def table (h : σ → UInt64) (cut : Nat) (g : Tariff σ τ) (a : Graph)
    (w cap : Nat) : Nat → Table σ τ
  | 0 => #[[Row.empty g]]
  | n+1 =>
    let prev := table h cut g a w cap n
    let i := a.input.size-(n+1)
    prev.push (step h cut g a w cap i (fetch a.input.size prev))

theorem table_eq (h : σ → UInt64) (cut : Nat) (g : Tariff σ τ) (a : Graph)
    (w cap n : Nat) :
    table h cut g a w cap n = build g a w cap n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [table,build,ih,equal]

end RCompress.LZ.Wave.Joint.Grouped
