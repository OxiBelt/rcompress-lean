import RCompress.Pipeline.OutputRequest

namespace RCompress.Brotli.Rolling.Quota
open Wire

inductive Event where
  | pending (next : Next)
  | send (x : Request) (rest : Bits)

def Event.shadow : Event → Next
  | .pending next => next
  | .send x rest => .more x.immediate rest

def Event.Safe (sent : Bytes) (q : Nat) : Event → Prop
  | .pending _ => True
  | .send x _ => x.Valid sent ∧ q ≤ x.bundle.size

def propose (limit quota : Nat) (e : Environment) (b : Bank) (last : Bool) (c : Coding)
    (s : Categories) (k : Nat) (op : Instruction) (bs r : Bits) :=
  let stop := fun (_ : Unit) => Event.pending (.pause (.body e b last c s k) bs)
  if op.sized then
    match Resume.prepare e b.size k op with
    | none => stop ()
    | some effect =>
      let used := op.literals.length+effect.length
      let rest := k-used
      if b.size+used+rest ≤ limit ∧
          Brotli.progress b.size (b.size+used) s op.categories bs r then
        let inserted := b.add op.literals
        if 2 ≤ e.window ∧ quota ≤ b.tape.out.size+used then
          .send ⟨inserted,e,last,c,op.categories,rest,effect⟩ r
        else
          .pending (.more (.body e (inserted.commit e effect) last c op.categories rest) r)
      else stop ()
  else stop ()

def event (k q : Nat) (u : State) (bs : Bits) : Event :=
  match u with
  | .body e b last c s (n+1) =>
    match (instruction e.context c s b.recent (b.prior 1) (b.prior 2) (n+1)).run bs with
    | none => .pending (.pause u bs)
    | some (op,r) => propose k q e b last c s (n+1) op bs r
  | _ => .pending (advance k u bs)

theorem proposal (limit quota : Nat) (e : Environment) (b : Bank) (last : Bool) (c : Coding)
    (s : Categories) (k : Nat) (op : Instruction) (bs r : Bits) :
    (propose limit quota e b last c s k op bs r).shadow =
      attempt limit e b last c s k op bs r := by
  simp only [propose,attempt]
  split
  · cases Resume.prepare e b.size k op
    · rfl
    · dsimp only
      split
      · split <;> rfl
      · rfl
  · rfl

theorem faithful (k q : Nat) (u : State) (bs : Bits) :
    (event k q u bs).shadow = advance k u bs := by
  cases u with
  | body e b last c s n =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [event,advance]
      cases (instruction e.context c s b.recent (b.prior 1) (b.prior 2) (n+1)).run bs
      · rfl
      · exact proposal ..
  | _ => rfl

theorem canSend {e : Environment} {b : Bank} {h : History} {sent : Bytes}
    (ok : b.Valid (capacity e) sent h) (limit quota : Nat) (last : Bool) (c : Coding)
    (s : Categories) (k : Nat) (op : Instruction) (bs r : Bits) :
    Event.Safe sent quota (propose limit quota e b last c s k op bs r) := by
  simp only [propose]
  split
  · cases ready : Resume.prepare e b.size k op with
    | none => trivial
    | some effect =>
      dsimp only
      split
      · split
        next yes =>
          have allowed := permitted ready
          have gate : access e (h.put op.literals).bytes.size effect := by
            rw [ok.size] at allowed;simpa [History.put]
          refine ⟨⟨yes.1,_,ok.add _,gate,nonzero ready⟩,?_⟩
          simpa [Request.bundle,Bundle.size,Bank.add,LZ.Tape.out_size,generated,Nat.add_assoc] using yes.2
        next => trivial
      · trivial
  · trivial

theorem safe {sent : Bytes} {u : State} {s : Resume.Stage} (tracks : Rel sent u s) (k q : Nat)
    (bs : Bits) : Event.Safe sent q (event k q u bs) := by
  cases tracks with
  | @body _ e b h last c cats n valid =>
    cases n with
    | zero => trivial
    | succ n =>
      rw [event]
      cases (instruction e.context c cats b.recent (b.prior 1) (b.prior 2) (n+1)).run bs
      · trivial
      · exact canSend valid ..
  | _ => trivial

end RCompress.Brotli.Rolling.Quota
