import RCompress.Formats.Zstd.Templates.Schedule.Robust.CappedLedger

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

def chooseBatch (s : State) (js : List Job) (b : Nat) (last : Bool) : Report :=
  if last then
    let l := loop js
    let q := l.view.best s
    ⟨q.marks,baseline js-q.saved,0⟩
  else withLimit s js b

theorem finalChoice (s : State) (js : List Job) (b : Nat) :
    chooseBatch s js b true = ⟨decisionAt s js,value s js,0⟩ := rfl

theorem validChoice (s : State) (js : List Job) (b : Nat) (last : Bool) :
    let q := chooseBatch s js b last
    Route s js q.marks q.cost ∧ q.risk ≤ 14 ∧ q.cost ≤ value s js+min b 6 ∧
    (last → q.cost = value s js ∧ q.risk = 0) ∧
    (last = false → Within s js q.marks q.cost q.risk) := by
  cases last with
  | false =>
    change Route s js (withLimit s js b).marks (withLimit s js b).cost ∧ _
    exact ⟨(capped s js b).run,(limits s js b).2,(limits s js b).1,by simp,
      fun _ => (capped s js b).future⟩
  | true =>
    rw [finalChoice]
    dsimp only
    exact ⟨(optimalAt _ _).1,by decide,Nat.le_add_right ..,by simp,by simp⟩

structure Packet where
  emitted : List Block
  state : State
  cost : Nat
  risk : Nat

def send (s : State) (xs : List Bytes) (b : Nat) (last : Bool) : Packet :=
  let a := chooseBatch s (jobs xs) b last
  ⟨segment last s a.marks xs.length xs,exitState s a.marks,a.cost,a.risk⟩

theorem transfer (s : State) (xs : List Bytes) (b : Nat) (last : Bool) :
    let packet := send s xs b last
    Locked s xs packet.emitted packet.state ∧
    (Group.body packet.emitted).length = packet.cost :=
  segmentSpec (validChoice s (jobs xs) b last).1 last

end Robust

end RCompress.Zstd.Templates.Schedule
