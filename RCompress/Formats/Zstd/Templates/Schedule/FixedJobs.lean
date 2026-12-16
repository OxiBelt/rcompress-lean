import RCompress.Formats.Zstd.Templates.TemplateVectors

namespace RCompress.Zstd.Templates.Schedule
open Huffman

abbrev Origin := Pairs.Origin
abbrev State := Option Origin

structure Job where
  plain : Nat
  reuse : Nat
  allowed : List Origin
  deriving Repr, DecidableEq

structure Mark where
  remaining : Nat
  origin : Origin
  deriving Repr, BEq, DecidableEq

def charge (old : State) (a : Origin) :=
  if old = some a then 0 else Reduction.bound a

def baseline (js : List Job) := (js.map Job.plain).sum

/-- No entry is written for an ordinary block. A mark records
    the number of following blocks, counted from zero. -/
inductive Route : State → List Job → List Mark → Nat → Prop where
  | nil (s) : Route s [] [] 0
  | keep {s j js ms cost} :
    Route s js ms cost → Route s (j::js) ms (j.plain+cost)
  | use {s j js ms cost a} :
    a ∈ j.allowed → Route (some a) js ms cost →
    Route s (j::js) (⟨js.length,a⟩::ms) (j.reuse+charge s a+cost)

theorem plain (s : State) (js : List Job) : Route s js [] (baseline js) := by
  induction js with
  | nil => exact .nil _
  | cons j js ih => exact .keep ih

theorem costBound {s : State} {a : Origin} :
    charge s a ≤ Reduction.bound a ∧ Reduction.bound a ≤ 14 := by
  refine ⟨?_,(Reduction.runs (Reduction.group a)).2.2.1⟩
  unfold charge
  split <;> omega

theorem length {s : State} {js : List Job} {ms : List Mark} {n : Nat}
    (h : Route s js ms n) : ms.length ≤ js.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | keep _ ih => rw [List.length_cons];omega
  | use _ _ ih => rw [List.length_cons,List.length_cons];omega

end RCompress.Zstd.Templates.Schedule
