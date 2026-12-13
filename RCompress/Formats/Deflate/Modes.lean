import RCompress.Formats.Deflate.Growth

namespace RCompress.Deflate.Live
open Wire LZ RCompress.Deflate.Dynamic

inductive Mode where
  | entry
  | plain (last : Bool) (more : Nat)
  | fields (last : Bool) (counts : Counts)
  | lengths (last : Bool) (pending : Growth)
  | codes (last : Bool) (tables : Codes)
  | endOfStream

def finish (last : Bool) : Mode := if last then .endOfStream else .entry

def bytes (last : Bool) : Nat → Mode
  | 0 => finish last
  | n+1 => .plain last n

def opened : Entry → Mode
  | .stored last n => bytes last n
  | .static last => .codes last fixed
  | .fields last c => .fields last c

def after (rule : Rule) (last : Bool) (s : Growth) : Option Mode :=
  if s.left = 0 then (s.build rule).map (fun b => .codes last (dynamic b))
  else some (.lengths last s)

def run (rule : Rule) (last : Bool) (s : Growth) (r : Run) : Option (Action Mode Token) := do
  if r.count ≤ s.left then
    let mode ← after rule last (s.add r)
    return ⟨mode,none⟩
  else none

def command (last : Bool) (c : Codes) (t : Item) : Action Mode Token :=
  ⟨if t.isNone then finish last else .codes last c,t⟩

def endFlag : Mode → Bool
  | .endOfStream => true
  | _ => false

def bound (pos : Nat) : Mode → Nat
  | .entry => 35+padding (pos+3)
  | .plain .. => 8
  | .fields .. => 57
  | .lengths .. => 14
  | .codes _ c => c.bound
  | .endOfStream => 0

def oneByte (bs : Bits) := (readLow 8 bs).map fun (n,tail) => (UInt8.ofNat n,tail)

theorem octet_exact : Exact oneByte (fun x bs => bs = octet x) := by
  intro bs x rest
  constructor
  · intro hit
    obtain ⟨⟨n,r⟩,read,v⟩ := Option.map_eq_some_iff.mp hit
    cases v
    obtain ⟨fit,eq⟩ := readLow_iff.mp read
    exact ⟨_,rfl,by simpa [octet,UInt8.toNat_ofNat',Nat.mod_eq_of_lt fit] using eq⟩
  · rintro ⟨front,rfl,rfl⟩
    simp [oneByte,octet,readLow_emit x.toNat_lt]

def mapped {β : Type} (reader : Reader β) (f : β → Option (Action Mode Token)) :
    Reader (Action Mode Token) := fun bs => do
  let (x,tail) ← reader bs
  let act ← f x
  return (act,tail)

def Maps {β : Type} (spec : β → Bits → Prop) (f : β → Option (Action Mode Token))
    (a : Action Mode Token) (bs : Bits) :=
  ∃ x, spec x bs ∧ f x = some a

theorem map_exact {β : Type} {reader : Reader β} {spec : β → Bits → Prop}
    (ok : Exact reader spec) (f : β → Option (Action Mode Token)) :
    Exact (mapped reader f) (Maps spec f) := by
  intro bs a tail
  constructor
  · intro hit
    obtain ⟨⟨x,r⟩,read,step⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨y,good,eq⟩ := Option.bind_eq_some_iff.mp step
    cases eq
    obtain ⟨front,h,left⟩ := (ok ..).mp read
    exact ⟨_,⟨x,h,good⟩,left⟩
  · rintro ⟨front,⟨x,valid,h⟩,rfl⟩
    have read := (ok (front++tail) x tail).mpr ⟨_,valid,rfl⟩
    simp [mapped,read,h]

def step (rule : Rule) (pos : Nat) : Mode → Reader (Action Mode Token)
  | .entry => mapped (head pos) fun e => some ⟨opened e,none⟩
  | .plain last n => mapped oneByte fun x => some ⟨bytes last n,some (.lit x)⟩
  | .fields last c => mapped (remainingMeta rule c) fun m => some ⟨.lengths last (.start m),none⟩
  | .lengths last s => mapped (readRun s.book s.previous) (run rule last s)
  | .codes last c => mapped (readItem c.ll c.dd) fun t => some (command last c t)
  | .endOfStream => fun _ => none

def Takes (rule : Rule) (pos : Nat) : Mode → Action Mode Token → Bits → Prop
  | .entry => Maps (Begins pos) fun e => some ⟨opened e,none⟩
  | .plain last n => Maps (fun x bs => bs = octet x) fun x => some ⟨bytes last n,some (.lit x)⟩
  | .fields last c => Maps (Describes rule c) fun m => some ⟨.lengths last (.start m),none⟩
  | .lengths last s => Maps (fun r : Run => fun bs =>
      r.Valid s.book s.previous ∧ bs = r.bits s.book) (run rule last s)
  | .codes last c => Maps (ItemSpec c.ll c.dd) fun t => some (command last c t)
  | .endOfStream => fun _ _ => False

theorem step_exact (rule : Rule) (pos : Nat) (s : Mode) :
    Exact (step rule pos s) (Takes rule pos s) := by
  cases s with
  | entry => rw [step,Takes];exact map_exact (head_exact _) _
  | plain => rw [step,Takes];exact map_exact octet_exact _
  | fields => rw [step,Takes];exact map_exact (descriptor_exact _ _) _
  | lengths last p =>
    apply map_exact (reader := readRun p.book p.previous)
    intro bs r tail;rw [readRun_iff];simp [and_assoc]
  | codes => rw [step,Takes];exact map_exact (readItem_exact _ _) _
  | endOfStream => intro bs x rest;simp [step,Takes]

theorem step_bound {rule : Rule} {pos : Nat} {s : Mode} {a : Action Mode Token} {front : Bits}
    (ok : Takes rule pos s a front) :
    endFlag s = false ∧ 0 < front.length ∧ front.length ≤ bound pos s := by
  cases s with
  | entry =>
    obtain ⟨_,start,_⟩ := ok;exact ⟨rfl,start.bound⟩
  | plain =>
    obtain ⟨_,rfl,_⟩ := ok;exact ⟨rfl,by simp,by simp [bound]⟩
  | fields =>
    obtain ⟨_,spec,_⟩ := ok
    have h := descriptor_size spec
    exact ⟨rfl,by omega,h.2⟩
  | lengths =>
    obtain ⟨_,⟨valid,rfl⟩,_⟩ := ok
    exact ⟨rfl,Growth.event_size valid⟩
  | codes last c =>
    obtain ⟨t,spec,_⟩ := ok
    have le := c.cap spec
    obtain ⟨ok,rfl⟩ := item_encoding.mp spec
    exact ⟨rfl,emit_pos ok,le⟩
  | endOfStream => exact False.elim ok

end RCompress.Deflate.Live
