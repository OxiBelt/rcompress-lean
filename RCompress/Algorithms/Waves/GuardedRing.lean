import RCompress.Algorithms.Waves.GuardedSelector

namespace RCompress.LZ.Wave.Joint.Gate
variable {σ τ : Type} [DecidableEq σ] {g : Tariff σ τ} {allow : Token → Bool}
  {a : Graph} {w cap : Nat}

namespace Picker
variable (sel : Picker g allow a w cap)

def compute (i : Nat) (q : Ring.Store σ τ) :=
  if i < a.input.size then (Row.order σ τ).prune
      (sel.expand i (fun j => q.read [] (j-i)))
  else [Row.empty g]

def build (slots : Nat) : Nat → Ring.Store σ τ
  | 0 => Local.Recent.init slots []
  | d+1 =>
    let old := build slots d
    old.push (sel.compute (a.input.size-d) old)

def search (start slots : Nat) :=
  finish g (sel.compute start (sel.build slots (a.input.size-start)))

theorem next (i : Nat) (q : Ring.Store σ τ) :
    sel.restore.compute i q = sel.compute i q := by
  rw [Selector.compute,Selector.step,sel.expansion];rfl

theorem ring (slots d : Nat) : sel.restore.build slots d = sel.build slots d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [Selector.build,build,ih,next]

theorem agrees {start : Nat} (valid : start ≤ a.input.size) (slots : Nat) :
    sel.restore.search slots start = sel.search start slots := by
  rw [Selector.search,Selector.row,Nat.sub_sub_self valid,next,ring];rfl

end Picker

section
variable (g : Tariff σ τ) (allow : Token → Bool) (a : Graph) (w cap : Nat)

omit [DecidableEq σ] in
theorem rooms (i : Nat) (read : Lookup σ τ) (ts : List Token) :
    (ts.filter (fits cap)).flatMap (proposals g w cap i read) =
      ts.flatMap (proposals g w cap i read) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.filter_cons,List.flatMap_cons]
    split
    · rw [List.flatMap_cons,ih]
    next bad => simp [proposals,bad] at *;assumption

omit [DecidableEq σ] in
theorem full_expand (i : Nat) (read : Lookup σ τ) :
    (full g allow a w cap).expand i read = Joint.expand (g.restrict allow) a w cap i read := by
  simp only [Picker.expand,full,admitted,Joint.expand]
  rw [← passed,rooms]

theorem full_next (i : Nat) (q : Ring.Store σ τ) :
    (full g allow a w cap).compute i q = Ring.compute (g.restrict allow) a w cap i q := by
  rw [Picker.compute,full_expand];rfl

theorem full_build (slots d : Nat) :
    (full g allow a w cap).build slots d = Ring.run (g.restrict allow) a w cap slots d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [Picker.build,Ring.run,ih,full_next]

theorem full_search (start slots : Nat) :
    (full g allow a w cap).search start slots =
      Ring.search (g.restrict allow) a w cap start slots := by
  rw [Picker.search,full_build,full_next];rfl

end

variable (j : Work) (sel : Picker g allow j.restricted j.width j.cap)

def run := sel.search j.history.length (min (span j.restricted) j.source.length)

theorem solved (wide : 0 < j.width) :
    Answer (g.restrict allow) j.routes j.width j.cap (run j sel) := by
  have ok : j.history.length ≤ j.restricted.input.size := by
    simp [Work.restricted,HistoryGraph.clip,Graph.indexed,Work.input]
  rw [run,← sel.agrees ok]
  exact j.selected _ _ wide

end RCompress.LZ.Wave.Joint.Gate
