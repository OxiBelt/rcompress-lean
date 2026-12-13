import RCompress.Formats.Brotli.RollingState

namespace RCompress.Brotli.Rolling
open Wire

def command (e : Environment) (b : Bank) (last : Bool) (c : Coding) (s : Categories) (k : Nat)
    (bs : Bits) : Option (State × Bits) := do
  if k = 0 then
    if s.covered then some (close e b last,bs) else none
  else
    let (op,r) ← (instruction e.context c s b.recent (b.prior 1) (b.prior 2) k).run bs
    if op.sized then
      let effect ← Resume.prepare e b.size k op
      let used := op.literals.length+effect.length
      return (.body e ((b.add op.literals).commit e effect) last c op.categories (k-used),r)
    else none

def read (s : State) (bs : Bits) : Option (State × Bits) :=
  match s with
  | .start t src ext =>
    ((window ext).run bs).map fun (w,r) => (.head (environment t src w) {},r)
  | .head e b =>
    (header.run bs).map fun (hd,r) => (.payload e b hd.last hd.kind,r)
  | .payload e b last .done => some (close e b last,bs)
  | .payload e b last (.metadata n) =>
    ((alignedLiteral (8-bs.length%8) n).run bs).map fun (_,r) => (close e b last,r)
  | .payload e b last (.raw n) =>
    ((alignedLiteral (8-bs.length%8) n).run bs).map fun (xs,r) => (close e (b.add xs) last,r)
  | .payload e b last (.coded n) =>
    ((coding e.large).run bs).map fun ((cats,c),r) => (.body e b last c cats n,r)
  | .body e b last c cats k => command e b last c cats k bs
  | .done .. => none

inductive Same (sent : Bytes) : Option (State × Bits) → Option (Resume.Stage × Bits) → Prop where
  | missing : Same sent none none
  | hit {u s rest} : Rel sent u s → Same sent (some (u,rest)) (some (s,rest))

variable {sent : Bytes} {u : State} {s : Resume.Stage} {e : Environment} {b : Bank} {h : History}

theorem plan_eq (ok : b.Valid (capacity e) sent h) (c : Coding) (s : Categories) (n : Nat) :
    instruction e.context c s b.recent (b.prior 1) (b.prior 2) n = plan e c s h n := by
  rw [plan,ok.2.2,ok.prior 1 (by unfold capacity;omega),ok.prior 2 (by unfold capacity;omega)]

theorem body (ok : b.Valid (capacity e) sent h) (last : Bool) (c : Coding)
    (s : Categories) (k : Nat) (bs : Bits) :
    Same sent (command e b last c s k bs) (Resume.readBody e h last c s k bs) := by
  simp only [command,Resume.readBody,plan_eq ok]
  split
  · split
    · exact .hit (Rel.closed ok last)
    · exact .missing
  · cases (plan e c s h k).run bs with
    | none => exact .missing
    | some p =>
      obtain ⟨op,r⟩ := p
      simp only [Option.bind_eq_bind,Option.bind_some,handoff,← Resume.refine_issue,ok.size]
      split
      · cases hit : Resume.prepare e h.bytes.size k op with
        | none => exact .missing
        | some action =>
          simp only [Option.map_some,Option.bind_some,Option.pure_def,Resume.commit_size h hit,
            Nat.add_sub_cancel_left]
          exact .hit (.body (ok.issue (by rw [ok.size];exact hit)))
      · exact .missing

theorem agreed (ok : Rel sent u s) (bs : Bits) :
    Same sent (read u bs) (Resume.read s bs) := by
  cases ok with
  | @start _ _ ext =>
    simp only [read,Resume.read,Resume.readAt]
    cases (window ext).run bs <;> first | exact .missing | exact .hit (.head (initial _))
  | head valid =>
    simp only [read,Resume.read,Resume.readAt]
    cases header.run bs <;> first | exact .missing | exact .hit (.payload valid)
  | @payload _ e b h last kind valid =>
    cases kind with
    | done => exact .hit (Rel.closed valid last)
    | raw n =>
      simp only [read,Resume.read,Resume.readAt]
      cases (alignedLiteral (8-bs.length%8) n).run bs <;>
        first | exact .missing | exact .hit (Rel.closed (valid.add _) last)
    | metadata n =>
      simp only [read,Resume.read,Resume.readAt]
      cases (alignedLiteral (8-bs.length%8) n).run bs <;>
        first | exact .missing | exact .hit (Rel.closed valid last)
    | coded n =>
      simp only [read,Resume.read,Resume.readAt]
      cases (coding e.large).run bs <;> first | exact .missing | exact .hit (.body valid)
  | body valid => exact body valid _ _ _ _ _
  | done => exact .missing

end RCompress.Brotli.Rolling
