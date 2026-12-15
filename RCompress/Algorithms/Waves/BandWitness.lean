import RCompress.Algorithms.Waves.BandProbes
import RCompress.Algorithms.Waves.HistorySpace

namespace RCompress.LZ.Wave.Rebase.Folded
open Shortcut.Bands Policy

def single (ts : List Token) (c : Nat) (menu : List Mode) (f : Fee) :=
  let w := Local.widest menu
  let seed := (Local.start w (Local.depth w) menu,#[some DP.first])
  let result := Shortcut.Bands.feed (Local.combine (Local.pushCost f)) c seed ts
  DP.readAt result.2 (ts.map Token.size).sum

def several {α : Type} (g : Metric α) (ts : List Token) (c : Nat) (menu : List Mode) :=
  let w := Local.widest menu
  let seed := (Local.start w (Local.depth w) menu,#[g.base])
  let result := Shortcut.Bands.feed (Local.combine (Local.pushFront g)) c seed ts
  Metric.readAt result.2 (ts.map Token.size).sum

theorem single_eq (ts : List Token) (c : Nat) (menu : List Mode) (f : Fee) :
    single ts c menu f = Local.plan menu f (Shortcut.program c ts) := by
  simp only [single,Local.plan,fused,Shortcut.length,Wave.length]
  rfl

theorem several_eq {α : Type} (g : Metric α) (ts : List Token) (c : Nat) (menu : List Mode) :
    several g ts c menu = History.rows g ts menu c := by
  simp only [several,History.rows,Local.frontier,fused,Shortcut.length,Wave.length]
  rfl

def decidePlan (ts : List Token) (menu : List Mode) (f : Fee) (budget allowed : Nat) :
    Option Choice := do
  let c ← (query ts menu f budget allowed).1
  let q ← single ts c menu f
  return ⟨c,q.cost,q.tasks⟩

def checked (p : Limits) (old credit : Nat) (ts : List Token) (menu : List Mode) (f : Fee)
    (budget allowed : Nat) : Answer :=
  if check p old credit ts then
    match decidePlan ts menu f budget (min p.window allowed) with
    | none => .infeasible
    | some x => .chosen x
  else .refused

theorem decide_eq (ts : List Token) (menu : List Mode) (f : Fee) (budget allowed : Nat) :
    decidePlan ts menu f budget allowed = Policy.choose ts menu f budget allowed := by
  simp only [decidePlan,Policy.choose,single_eq,query_eq]

theorem checked_eq (p : Limits) (old credit : Nat) (ts : List Token) (menu : List Mode)
    (f : Fee) (budget allowed : Nat) :
    checked p old credit ts menu f budget allowed = Policy.plan p old credit ts menu f budget allowed := by
  rw [checked,Policy.plan,decide_eq]
  cases Policy.choose ts menu f budget (min p.window allowed) <;> rfl

end RCompress.LZ.Wave.Rebase.Folded

namespace RCompress.LZ.Wave.Rebase.Folded

variable {α : Type} [DecidableEq α] (g : Metric α)

def histories (ts : List Token) (menu : List Mode) (hi : Nat) :=
  let cs := Bounds.keys (Local.widest menu) hi ts
  cs.foldl (fun s c => History.push s c (several g ts c menu)) {}

theorem histories_eq (ts : List Token) (menu : List Mode) (hi : Nat) :
    histories g ts menu hi = History.scan g ts menu hi := by
  simp only [histories,several_eq]
  rfl

theorem output (ts : List Token) (menu : List Mode) (hi : Nat) :
    (histories g ts menu hi).output.reverse = History.frontier g ts menu hi := by
  rw [histories_eq,History.output]

theorem covers {ts : List Token} {menu : List Mode} {p : Limits} {h out : Bytes}
    (valid : Expands p h ts out) (hi c : Nat) (x : α) :
    (c,x) ∈ ((histories g ts menu hi).output.reverse.map Label.price) ↔
      History.Efficient g ts menu hi c x := by
  rw [output,History.exact g valid]

end RCompress.LZ.Wave.Rebase.Folded
