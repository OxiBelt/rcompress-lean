import RCompress.Formats.Container.Channel
import RCompress.Formats.Container.Assembly

namespace RCompress.Container

structure Active where
  stream : Channel
  previousRepeat : Bool

abbrev Live := Option Active

def Stopped : Live → Prop
  | none => True
  | some a => a.stream.Closed

def stopped : Live → Bool
  | none => true
  | some a => a.stream.closed

theorem stopped_iff {s : Live} : stopped s = true ↔ Stopped s := by
  cases s with
  | none => simp [stopped,Stopped]
  | some => exact Channel.closed_iff

def canKeep (consumer : Kind) (a : Active) :=
  consumer.repeatOnly = true → a.previousRepeat = true

instance (consumer : Kind) (a : Active) : Decidable (canKeep consumer a) := by
  unfold canKeep;infer_instance

/-- A fresh codec can replace only a closed predecessor. A repeat
    chunk can inherit only another repeat's decoder. -/
inductive Connect (p : Policy) (s : Brotli.Standard) (b : Bank) (pos : Nat) (k : Kind) :
    Live → Codec → Channel → Nat → Prop where
  | keep {a n} : canKeep k a → Connect p s b pos k (some a) (.keep n) a.stream n
  | brotli {old n} : Stopped old →
    Connect p s b pos k old (.br n) (Channel.init s.context (Brotli.ordinary s) false) n
  | shared {old n rs file} : Stopped old → Assembly.Supplies p b k pos rs file →
    Connect p s b pos k old (.shared n rs) (Channel.init s.context (file.compile s) true) n

def connect (p : Policy) (s : Brotli.Standard) (b : Bank) (pos : Nat) (k : Kind)
    (old : Live) (codec : Codec) : Option (Channel × Nat) := do
  match codec with
  | .raw => none
  | .keep n =>
    let a ← old
    if canKeep k a then some (a.stream,n) else none
  | .br n =>
    if stopped old then some (Channel.init s.context (Brotli.ordinary s) false,n)
    else none
  | .shared n refs =>
    if stopped old then
      let file ← Assembly.get p b k pos refs
      some (Channel.init s.context (file.compile s) true,n)
    else none

variable {p : Policy} {s : Brotli.Standard} {bank : Bank} {pos n limit : Nat} {kind : Kind}
  {old next : Live} {codec : Codec} {ch : Channel} {bs out : Bytes}

theorem connect_iff :
    connect p s bank pos kind old codec = some (ch,n) ↔ Connect p s bank pos kind old codec ch n := by
  constructor
  · intro h
    cases codec with
    | raw => contradiction
    | keep =>
      obtain ⟨a,rfl,got⟩ := Option.bind_eq_some_iff.mp h
      split at got
      next permitted => cases got;exact .keep permitted
      next => contradiction
    | br =>
      rw [connect] at h
      split at h
      next endOk => cases h; exact .brotli (stopped_iff.mp endOk)
      next => contradiction
    | shared =>
      rw [connect] at h
      split at h
      next endOk =>
        obtain ⟨_,dict,done⟩ := Option.bind_eq_some_iff.mp h
        cases done
        exact .shared (stopped_iff.mp endOk) (Assembly.get_iff.mp dict)
      next => contradiction
  · intro spec
    cases spec with
    | keep ok => simp only [connect,Option.bind_eq_bind,Option.bind_some,ok,↓reduceIte]
    | brotli done => simp [connect,stopped_iff.mpr done]
    | shared done parts => simp [connect,stopped_iff.mpr done,Assembly.get_iff.mpr parts]

theorem Connect.compressed (link : Connect p s bank pos kind old codec ch n) :
    codec.count = some n := by cases link <;> rfl

theorem Connect.new {q : Nat} (link : Connect p s bank pos kind old (.keep q) ch n) :
    ∃ a, old = some a ∧ ch = a.stream ∧ q = n ∧ canKeep kind a := by
  cases link with | keep ok => exact ⟨_,rfl,rfl,rfl,ok⟩

inductive Decode (p : Policy) (s : Brotli.Standard) (b : Bank) (pos : Nat) (kind : Kind)
    (old : Live) (limit : Nat) (input : Bytes) : Codec → Live → Bytes → Prop where
  | raw : Stopped old → input.length ≤ limit → Decode p s b pos kind old limit input .raw none input
  | compressed {codec ch n out dest} : Connect p s b pos kind old codec ch n →
      Channel.Cut (limit+ch.sent) ch input n dest out →
      Decode p s b pos kind old limit input codec (some ⟨dest,kind.repeatOnly⟩) out

def decodeItem (p : Policy) (s : Brotli.Standard) (b : Bank) (pos : Nat) (kind : Kind)
    (old : Live) (limit : Nat) (input : Bytes) (codec : Codec) : Option (Live × Bytes) := do
  if codec = .raw then
    if stopped old ∧ input.length ≤ limit then some (none,input) else none
  else
    let (ch,n) ← connect p s b pos kind old codec
    let (dest,out) ← Channel.advance (limit+ch.sent) ch input n
    return (some ⟨dest,kind.repeatOnly⟩,out)

theorem decodeItem_iff :
    decodeItem p s bank pos kind old limit bs codec = some (next,out) ↔
    Decode p s bank pos kind old limit bs codec next out := by
  constructor
  · intro h
    rw [decodeItem] at h
    split at h
    next raw =>
      subst codec
      split at h
      next cap => cases h;exact .raw (stopped_iff.mp cap.1) cap.2
      next => contradiction
    next =>
      obtain ⟨⟨_,_⟩,connected,more⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨_,_⟩,cut,eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
      exact .compressed (connect_iff.mp connected) (Channel.advance_iff.mp cut)
  · intro spec
    cases spec with
    | raw canStop bound => simp [decodeItem,stopped_iff.mpr canStop,bound]
    | @compressed codec ch n out dest link cut =>
      have ne : codec ≠ .raw := by cases link <;> simp
      simp [decodeItem,ne,connect_iff.mpr link,Channel.advance_iff.mpr cut]

theorem Decode.bounded (ok : Decode p s bank pos kind old limit bs codec next out) :
    out.length ≤ limit ∧ (codec.count.getD bs.length) = out.length := by
  cases ok with
  | raw _ le => exact ⟨le,rfl⟩
  | compressed link cut =>
    have amount := cut.amount
    have sent := cut.2.2.1
    rw [link.compressed,Option.getD_some]
    omega

end RCompress.Container
