import RCompress.Pipeline.HeaderPause

namespace RCompress.Brotli.Micro.Split
open Wire Rolling

inductive Mode (k : Nat)
  | plain (c : Cursor k)
  | staged (d : Delay k)

variable {k w : Nat} {a : AtCode k} {h : History} {sent : Bytes}
  {f : Bytes → Option Bytes} {old : Bits} {c : Cursor k}

def Resting (w : Nat) (sent : Bytes) (f : Bytes → Option Bytes) : Mode k → Prop
  | .plain c => Idle k sent f c ∧ Sound c.node ∧ c.suffix.length ≤ 222
  | .staged d => Delayed w sent f d

def Outcome (w : Nat) (sent : Bytes) (f : Bytes → Option Bytes) : Option (Mode k) → Prop
  | none => ∀ xs, f xs = none
  | some m => Resting w sent f m

def lower (w : Nat) (a : AtCode k) (bs : Bits) : Option (Mode k) :=
  match (Script.scan w (Staged.Choices.adaptive a.env.large w) bs {}).event with
  | .pause p r => some (.staged ⟨a,p,r⟩)
  | _ => none

theorem lowerOK (room : 24 ≤ w) (live : a.live sent h) (calm : Quiet k old (.outer (a.before h))) :
    Outcome w sent (Future k (.outer (a.before h)) old) (lower w a old) := by
  have miss := silence live calm
  have first := (Staged.Choices.model a.env.large room).start old
  obtain ⟨_,all,now⟩ := first
  rw [List.append_nil] at now
  have correct := routeOK live now all
  rw [lower]
  cases step : Script.scan w (Staged.Choices.adaptive a.env.large w) old {} with
  | mk event stats =>
    rw [step] at correct now
    cases event with
    | invalid => exact correct
    | pause => exact correct
    | finish => rw [miss] at now;contradiction

def convert (w : Nat) (c : Cursor k) : Option (Mode k) :=
  match eq : c.node with
  | .outer (.payload e b last (.coded n)) => lower w ⟨e,b,last,n,eq ▸ c.valid⟩ c.suffix
  | _ => some (.plain c)

theorem convertOK (room : 24 ≤ w) (idle : Idle k sent f c) (ok : Sound c.node)
    (below : Capped.Below c) : Outcome w sent f (convert w c) := by
  rw [convert];split
  next e b last n eq =>
    let a : AtCode k := ⟨e,b,last,n,eq ▸ c.valid⟩
    change Outcome w sent f (lower w a c.suffix)
    obtain ⟨v,sim,rfl,calm⟩ := idle
    rw [eq] at sim
    cases sim with
    | outer rel cap =>
      cases rel with
      | @payload _ _ _ h _ _ valid => exact lowerOK (h := h) room ⟨valid,cap⟩ calm
  next skip =>
    refine ⟨idle,ok,?_⟩
    have bound := (Capped.envelopeOK c.node).1
    rw [Capped.envelope] at bound
    · unfold Capped.Below at below;omega
    · exact skip

end RCompress.Brotli.Micro.Split
