import RCompress.Cost.Ahead
import RCompress.Formats.Deflate.TrainedFields

namespace RCompress.Deflate.Live
open Wire LZ

/-- The bound includes both symbol codes and all extra fields.
    Alphabet construction happens outside the item loop. -/
structure Codes where
  ll : Alphabet
  dd : Alphabet
  bound : Nat
  pos : 0 < bound
  fits : bound ≤ 48
  cap : ∀ {t bs}, ItemSpec ll dd t bs → bs.length ≤ bound

def fixed : Codes where
  ll := fixedLL
  dd := fixedD
  bound := 31
  pos := by decide
  fits := by decide
  cap := by
    intro t bs item
    obtain ⟨ok,rfl⟩ := item_encoding.mp item
    cases t with
    | none => decide +kernel
    | some tok =>
      have le := (Packed.token_bits ok).2
      rw [Packed.token_eq ok] at le;exact le

def dynamic (b : Dynamic.Books) : Codes where
  ll := b.ll
  dd := b.dd
  bound := 48
  pos := by decide
  fits := by decide
  cap := by
    intro t bs item
    obtain ⟨ok,rfl⟩ := item_encoding.mp item
    cases t with
    | none => exact Nat.le_trans (Training.word_limit b.left 256) (by decide)
    | some tok =>
      have le := (Training.field_limit ok).2
      rw [Training.field_eq ok] at le;exact le

def consume (c : Codes) (s : Bool) (bs : Bits) : Option (Action Bool Token × Bits) := do
  if s then none else
    let (t,r) ← readItem c.ll c.dd bs
    return (⟨t.isNone,t⟩,r)

def event (c : Codes) (s : Bool) (a : Action Bool Token) (bs : Bits) :=
  s = false ∧ ItemSpec c.ll c.dd a.emit bs ∧ a.next = a.emit.isNone

def bodyMachine (c : Codes) : Machine Bool Token where
  done := id
  read := consume c
  takes := event c
  bound _ := c.bound
  exact := by
    intro s bs a rest
    constructor
    · intro hit
      rw [consume] at hit
      split at hit
      · contradiction
      next notEnd =>
        obtain ⟨⟨t,r⟩,read,ret⟩ := Option.bind_eq_some_iff.mp hit
        cases ret
        obtain ⟨front,ok,eq⟩ := (readItem_exact _ _ ..).mp read
        exact ⟨front,⟨Bool.eq_false_iff.mpr notEnd,ok,rfl⟩,eq⟩
    · obtain ⟨last,t⟩ := a
      rintro ⟨front,⟨rfl,ok,shape⟩,rfl⟩
      change last = t.isNone at shape;subst last
      have read := (readItem_exact c.ll c.dd (front++rest) t rest).mpr ⟨_,ok,rfl⟩
      simp [consume,read]
  sized := by
    intro s a front step
    obtain ⟨rfl,ok,_⟩ := step
    have bound := c.cap ok
    obtain ⟨valid,rfl⟩ := item_encoding.mp ok
    exact ⟨rfl,emit_pos valid,bound⟩

variable {c : Codes} {bs : Bits} {ts : List Token}

theorem end_trace (ok : (bodyMachine c).Trace true bs ts) : bs = [] ∧ ts = [] := by
  cases ok with
  | stop => exact ⟨rfl,rfl⟩
  | push step => have h : true = false := step.1;contradiction

theorem trace_eq : (bodyMachine c).Trace false bs ts ↔ BodySpec c.ll c.dd ts bs := by
  constructor
  · intro path
    generalize eq : false = s at path
    induction path with
    | @stop base done =>
      subst base
      have : false = true := done
      contradiction
    | @push s a front tail xs step later ih =>
      obtain ⟨next,t⟩ := a
      change event _ _ ⟨next,t⟩ _ at step
      obtain ⟨_,valid,eq⟩ := step
      change next = t.isNone at eq;subst next
      cases t with
      | none =>
        obtain ⟨rfl,rfl⟩ := end_trace later
        simp only [List.append_nil];exact .endCode valid
      | some t => exact .next valid (ih rfl)
  · intro spec
    induction spec with
    | @endCode front stop =>
      have step : (bodyMachine c).takes false ⟨true,none⟩ front := ⟨rfl,stop,rfl⟩
      simpa using Machine.Trace.push step (Machine.Trace.stop (s := true) rfl)
    | @next t rest front tail item _ ih =>
      exact .push (a := ⟨false,some t⟩) ⟨rfl,item,rfl⟩ ih

theorem fits (c : Codes) : (bodyMachine c).Fits := fun _ => Nat.le_trans c.fits (by decide)

theorem ready (c : Codes) : (bodyMachine c).Ready ⟨false,[]⟩ :=
  Machine.start rfl c.pos

theorem body_eq (c : Codes) (xs rest : Bytes) (ts : List Token) (limit : Nat) :
    (bodyMachine c).bulk limit ⟨false,[]⟩ xs = .done ts rest ↔
      ∃ data pad, BodySpec c.ll c.dd ts data ∧ pad.length < 8 ∧
        unpack xs = data ++ (pad ++ unpack rest) := by
  rw [Machine.bulk_eq (ready c),Machine.completed (ready c)]
  simp only [trace_eq,List.nil_append]

end RCompress.Deflate.Live
