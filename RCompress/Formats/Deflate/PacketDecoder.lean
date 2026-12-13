import RCompress.Cost.LiveBounds
import RCompress.Pipeline.WirePackets

namespace RCompress.LZ.Flow
open Wire
variable {σ H : Type}

def Reply.extract : Reply σ H → Option (Bytes × Bytes)
  | .done out _ rest => some (out,rest)
  | _ => none

theorem observed (r : Reply σ Ring) : r.observe.extract = r.extract := by
  cases r <;> rfl

def recover (e : Tape.Engine) (p : Limits) (s : Context σ) (xs : Machine.Result σ Token) :=
  match xs with
  | .done ts tail =>
    match Tape.run e p s.tape s.left ts with
    | .ok (u,_) => some (u.out.toList,tail)
    | .error _ => none
  | _ => none

theorem ideal_eq (m : Machine σ Token) (p : Limits) (e : Tape.Engine) (s : Context σ) (xs : Bytes) :
    (close (ideal m e p s xs)).extract = recover e p s (m.reference s.cursor xs) := by
  let v := m.drain s.cursor.state (s.cursor.pending++unpack xs)
  change (close (applyBatch m e p s v)).extract = recover e p s (m.finish v)
  cases hit : Tape.run e p s.tape s.left v.output with
  | error err =>
    rw [applyBatch,hit,Machine.finish];dsimp only
    split
    · rw [recover,hit];rfl
    split <;> rfl
  | ok value =>
    obtain ⟨u,k⟩ := value
    rw [applyBatch,hit,Machine.finish];dsimp only
    rw [classify]
    by_cases done : m.done v.state = true
    · rw [ite_eq_left done,ite_eq_left done,recover,hit];rfl
    rw [ite_eq_right done,ite_eq_right done]
    split <;> rfl

end RCompress.LZ.Flow

namespace RCompress.Deflate.Streaming
open Wire LZ

abbrev Port := Flow.Port Live.Control Ring
abbrev Reply := Flow.Reply Live.Control Ring

structure Config where
  rule : Dynamic.Rule := .complete
  window : Nat := 32768
  width : Nat := 8
  engine : Tape.Engine := Tape.splitEngine

def reader (c : Config) := Live.parser c.rule

def start (c : Config) (h : Bytes) (k : Nat) : Port :=
  Flow.start Live.initial (Fused.policy c.window) h k

def feed (c : Config) (s : Port) (xs : Bytes) :=
  Flow.packet (reader c) c.engine (Fused.policy c.window) c.width s xs

def run (c : Config) (h : Bytes) (k : Nat) (xs : Bytes) := feed c (start c h k) xs

def receive (c : Config) (h : Bytes) (k : Nat) (chunks : List Flow.Chunk) :=
  Flow.receive (reader c) (Fused.policy c.window) (start c h k) chunks

def strict (reply : Reply) : Option Bytes := do
  let (out,tail) ← reply.extract
  if tail = [] then some out else none

def decode (k : Nat) (xs : Bytes) := strict (run {} [] k xs)

theorem opened (c : Config) (h : Bytes) (k : Nat) :
    Flow.Live (reader c) (Fused.policy c.window) (start c h k) h :=
  Flow.begin (Live.ready_parser _) _ _ _

theorem invariant (c : Config) (h : Bytes) (k : Nat) (chunks : List Flow.Chunk) :
    (receive c h k chunks).observe = (run c h k (chunks.flatMap Flow.Chunk.input)).observe :=
  Flow.invariant (opened c h k) chunks c.engine c.width

theorem same (c : Config) (h : Bytes) (k : Nat) (xs : Bytes) :
    (run c h k xs).extract = readStream c.rule c.window h k xs := by
  let s := (start c h k).context
  let p := Fused.policy c.window
  have eq : s.cursor = Live.initial := Flow.store_eq _
  have ref := Machine.Refill.Problem.measured ⟨reader c,c.width,Live.initial,xs⟩
    (Live.fits_parser _) (Live.ready_parser _)
  have control : (Live.tokens c.rule c.width xs).1 = (reader c).reference s.cursor xs := by
    rw [eq,reader,← Machine.feed_eq (Live.ready_parser c.rule)]
    exact ref.1
  rw [run,feed,Flow.stored (opened c h k),Flow.ideal_eq,← Live.same _ c.width c.engine,
    Live.parse,control]
  cases (reader c).reference s.cursor xs with
  | bad | more => rfl
  | done ts tail =>
    simp only [Flow.recover,Live.expand,start,Flow.start,Flow.Port.context,Tape.init]
    cases Tape.run c.engine (Fused.policy c.window)
        ⟨Ring.start (Fused.policy c.window).window h,#[]⟩ k ts with
    | error => rfl
    | ok z => cases z;rfl

theorem composed (c : Config) (h : Bytes) (k : Nat) (chunks : List Flow.Chunk) :
    (receive c h k chunks).extract =
      readStream c.rule c.window h k (chunks.flatMap Flow.Chunk.input) := by
  rw [← Flow.observed,invariant,Flow.observed,same]

theorem decode_eq (k : Nat) (xs : Bytes) : decode k xs = inflate k xs := by
  rw [decode,strict,same];rfl

end RCompress.Deflate.Streaming
