import RCompress.Algorithms.Waves.GroupedStep

namespace RCompress.LZ.Wave.Joint.Grouped
open Local

variable {σ τ : Type} [DecidableEq σ]
    (h : σ → UInt64) (cut : Nat) (g : Tariff σ τ)

def compute (a : Graph) (w cap i : Nat) (q : Joint.Ring.Store σ τ) :=
  Grouped.step h cut g a w cap i (fun j => q.read [] (j-i))

def run (a : Graph) (w cap slots : Nat) : Nat → Joint.Ring.Store σ τ
  | 0 => Recent.init slots []
  | d+1 =>
    let old := run a w cap slots d
    old.push (compute h cut g a w cap (a.input.size-d) old)

def root (a : Graph) (w cap i slots : Nat) :=
  compute h cut g a w cap i (run h cut g a w cap slots (a.input.size-i))

def plan (j : Work) :=
  finish g (root h cut g j.restricted j.width j.cap j.history.length
    (Joint.Ring.horizon j.restricted j.history.length))

theorem step_eq (a : Graph) (w cap i : Nat) (q : Joint.Ring.Store σ τ) :
    compute h cut g a w cap i q = Joint.Ring.compute g a w cap i q :=
  Grouped.equal ..

theorem run_eq (a : Graph) (w cap slots d : Nat) :
    run h cut g a w cap slots d = Joint.Ring.run g a w cap slots d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [run,Joint.Ring.run,ih,step_eq]

theorem root_eq (a : Graph) (w cap i slots : Nat) :
    root h cut g a w cap i slots = Joint.Ring.initial g a w cap i slots := by
  rw [root,run_eq,step_eq]
  rfl

theorem plan_eq (j : Work) : plan h cut g j = j.solve g := by
  rw [plan,root_eq,← j.equal]
  rfl

theorem valid (j : Work) (wide : 0 < j.width) :
    Answer g j.routes j.width j.cap (plan h cut g j) := by
  rw [plan_eq];exact j.valid g wide

end RCompress.LZ.Wave.Joint.Grouped
