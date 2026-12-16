import RCompress.Formats.Zstd.Templates.Schedule.Robust.CommitmentPrice

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

structure Report where
  marks : List Mark
  cost : Nat
  risk : Nat
  deriving DecidableEq, Repr, BEq

/-- One forward ledger. Read only the smaller exit set, then
    recover the selected log and its two separate prices. -/
def decideBatch (s : State) (js : List Job) : Report :=
  let l := run s js
  let p := compareExits s js l
  let choice := l.view.best p.decision
  ⟨invert js.length choice.marks,estimate l js+p.added,p.limit⟩

theorem decision (s : State) (js : List Job) :
    decideBatch s js = ⟨robust s js,paid s js,allowance (benefit s js)⟩ := by
  obtain ⟨a,b,c⟩ := onePass s js
  simp only [decideBatch,a,b,c,accurate]
  rw [run_eq,forward]
  rfl

theorem minimax (s : State) (js : List Job) :
    let a := decideBatch s js
    Minimax s js a.marks a.cost a.risk := by
  rw [decision]
  dsimp only
  exact design s js

theorem realized (s : State) (js : List Job) :
    let a := decideBatch s js
    ∃ x : Bytes, x.length ≤ 38 ∧
      a.cost+value (exitState s a.marks) [job x] = value s (js++[job x])+a.risk := by
  rw [decision]
  dsimp only
  have h := design s js
  by_cases zero : allowance (benefit s js) = 0
  · refine ⟨[],by decide,?_⟩
    have high := h.2.1 [job []]
    have low := candidate h.1 [job []]
    omega
  · obtain ⟨x,small,lt⟩ := counter h.1
      (show allowance (benefit s js)-1 < allowance (benefit s js) by omega)
    have hi := h.2.1 [job x]
    exact ⟨x,small,by omega⟩

theorem reportBounds (s : State) (js : List Job) :
    let a := decideBatch s js
    a.cost ≤ value s js+6 ∧ a.risk ≤ 14 ∧ a.marks.length ≤ js.length := by
  rw [decision]
  dsimp only
  exact ⟨(paidBound s js).1,cap s js,length (design s js).1⟩

end Robust

end RCompress.Zstd.Templates.Schedule
