import RCompress.Formats.Brotli.Copy

namespace RCompress.Brotli
open Wire

structure Inserted where
  category : Category
  newest : UInt8
  older : UInt8
  bytes : Bytes

def literals (t : ContextTables) (c : Coding) (s : Category) (x y : UInt8)
    (rev : Bytes) : Nat → Grammar Inserted
  | 0 => pure ⟨s,x,y,rev.reverse⟩
  | n+1 => do
    let kind ← s.request
    let mode ← Grammar.requireSome (c.modes[kind.current]?)
    let book ← Grammar.requireSome (c.literal kind.current (contextID t mode x y))
    let b ← book.symbol
    if b < 256 then literals t c kind (UInt8.ofNat b) x (UInt8.ofNat b :: rev) n
    else Grammar.reject

theorem literals_count {t c s x y rev n bits tail inserted}
    (got : (literals t c s x y rev n).run bits = some (inserted,tail)) :
    inserted.bytes.length = n + rev.length := by
  induction n generalizing s x y rev bits with
  | zero =>
    cases got
    simp
  | succ n ih =>
    simp only [literals,Grammar.run_bind,Option.bind_eq_some_iff,Prod.exists] at got
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,done⟩ := got
    split at done
    next =>
      have := ih done
      rw [List.length_cons] at this
      omega
    next => contradiction

structure Instruction where
  literals : Bytes
  reference : Option Reference
  categories : Categories

def command (c : Coding) (i : Category) : Grammar (Command × Category) := do
  let kind ← i.request
  let book ← Grammar.requireSome c.commands[kind.current]?
  let tag ← book.symbol
  if tag < 704 then
    let q ← commandLengths tag
    return (q,kind)
  else Grammar.reject

def reference (t : ContextTables) (c : Coding) (d : Category) (recent : Recent)
    (q : Command) (ins : Inserted) : Grammar (Reference × Category) := do
  let (tag,category) ←
    if q.implicitDistance then pure (0,d)
    else do
      let kind ← d.request
      let book ← Grammar.requireSome (c.distance kind.current q.copy)
      let tag ← book.symbol
      pure (tag,kind)
  let distance ← c.params.distance recent tag
  let mode ← Grammar.requireSome c.modes[ins.category.current]?
  return (⟨tag,distance,q.copy,contextID t mode ins.newest ins.older⟩,category)

def instruction (t : ContextTables) (c : Coding) (s : Categories)
    (recent : Recent) (x y : UInt8) (remaining : Nat) : Grammar Instruction := do
  let (q,i) ← command c s.commands
  if q.insert > remaining then Grammar.reject else
    let ins ← literals t c s.literals x y [] q.insert
    if q.insert = remaining then
      return ⟨ins.bytes,none,⟨ins.category,i,s.distances⟩⟩
    else
      let (v,d) ← reference t c s.distances recent q ins
      return ⟨ins.bytes,some v,⟨ins.category,i,d⟩⟩

def plan (e : Environment) (c : Coding) (s : Categories) (h : History) (remaining : Nat) :=
  instruction e.context c s h.recent (h.prior 1) (h.prior 2) remaining

variable {e : Environment} {c : Coding} {s : Categories} {h next : History} {k : Nat}
  {op : Instruction} {bits tail : Bits}

theorem insertion_gate (ok : (plan e c s h k).run bits = some (op,tail)) :
    op.literals.length ≤ k ∧ (op.reference = none ↔ op.literals.length = k) := by
  rw [plan,instruction,Grammar.run_bind] at ok
  obtain ⟨⟨⟨q,i⟩,r⟩,_,more⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at more
  split at more
  next => contradiction
  next le =>
    rw [Grammar.run_bind] at more
    obtain ⟨⟨ins,b⟩,got,done⟩ := Option.bind_eq_some_iff.mp more
    have length := literals_count got
    simp only [List.length_nil,Nat.add_zero] at length
    dsimp only at done
    split at done
    next endEq =>
      cases done
      simp [length,endEq]
    next ne =>
      rw [Grammar.run_bind] at done
      obtain ⟨⟨⟨_,_⟩,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp done
      cases eq
      simp [length,ne]
      omega

def issue (e : Environment) (h : History) (k : Nat) (op : Instruction) : Option History :=
  let after := h.put op.literals
  match op.reference with
  | none => some after
  | some ref => copy e after ref (k-op.literals.length)

def Applies (e : Environment) (h : History) (op : Instruction) (result : History) :=
  match op.reference with
  | none => result = h.put op.literals
  | some v => CopySpec e (h.put op.literals) v result

theorem Applies.grows (ok : Applies e h op next) : h.bytes.size + op.literals.length ≤ next.bytes.size := by
  unfold Applies at ok
  split at ok
  next => subst next; simp [History.put]
  next => simpa [History.put] using ok.grows

theorem issue_iff (gate : op.literals.length ≤ k) :
    issue e h k op = some next ↔ Applies e h op next ∧ next.bytes.size ≤ h.bytes.size + k := by
  cases r : op.reference with
  | none =>
    simp only [issue,Applies,r,Option.some.injEq]
    constructor
    · rintro rfl
      simp [History.put,gate]
    · exact fun v => v.1.symm
  | some v =>
    simp only [issue,Applies,r,copy_iff]
    have size : (h.put op.literals).bytes.size = h.bytes.size + op.literals.length := by
      simp [History.put]
    rw [size,show h.bytes.size + op.literals.length + (k-op.literals.length) =
        h.bytes.size + k by omega]

end RCompress.Brotli
