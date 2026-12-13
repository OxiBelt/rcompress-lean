import RCompress.Pipeline.BrotliTransfer
import RCompress.Pipeline.BrotliAdvance

namespace RCompress.Brotli.Rolling
open Wire

inductive State where
  | start (ctx : ContextTables) (src : Sources) (extended : Bool)
  | head (e : Environment) (bank : Bank)
  | payload (e : Environment) (bank : Bank) (last : Bool) (kind : Kind)
  | body (e : Environment) (bank : Bank) (last : Bool) (c : Coding) (cats : Categories) (n : Nat)
  | done (bank : Bank) (w : Nat)

def close (e : Environment) (b : Bank) (last : Bool) :=
  if last then State.done b (capacity e) else .head e b

def State.stored : State → Bank
  | .start .. => {}
  | .head _ b | .payload _ b .. | .body _ b .. | .done b _ => b

def State.window : State → Nat
  | .start .. => 0
  | .head e _ | .payload e .. | .body e .. => capacity e
  | .done _ w => w

def State.pending (s : State) := s.stored.tape.out

def State.demand : State → Nat
  | .start .. => 0
  | .head _ b | .done b _ => b.size
  | .payload _ b last kind => b.size + (Header.mk last kind).size
  | .body _ b _ _ _ n => b.size + n

def State.rank : State → Nat
  | .payload .. => 1
  | .body _ _ _ _ s _ => s.rank+1
  | _ => 0

def State.drain : State → State
  | .start t s ext => .start t s ext
  | .head e b => .head e (b.emit (capacity e))
  | .payload e b f k => .payload e (b.emit (capacity e)) f k
  | .body e b f c s n => .body e (b.emit (capacity e)) f c s n
  | .done b w => .done (b.emit w) w

inductive Rel : Bytes → State → Resume.Stage → Prop where
  | start {ctx src ext} : Rel [] (.start ctx src ext) (.start ctx src ext)
  | head {sent e b h} : Bank.Valid b (capacity e) sent h → Rel sent (.head e b) (.head e h)
  | payload {sent e b h f k} : Bank.Valid b (capacity e) sent h →
      Rel sent (.payload e b f k) (.payload e h f k)
  | body {sent e b h f c s n} : Bank.Valid b (capacity e) sent h →
      Rel sent (.body e b f c s n) (.body e h f c s n)
  | done {sent b w h} : Bank.Valid b w sent h → Rel sent (.done b w) (.done h)

variable {sent : Bytes} {u : State} {s : Resume.Stage} {e : Environment} {b : Bank} {h : History}

theorem Rel.closed (ok : b.Valid (capacity e) sent h) (f : Bool) :
    Rel sent (close e b f) (Resume.after e h f) := by
  cases f
  · exact .head ok
  · exact .done ok

theorem Rel.size (ok : Rel sent u s) : u.stored.size = s.produced := by
  cases ok with
  | start => rfl
  | head h | payload h | body h | done h => exact h.size

theorem Rel.demand (ok : Rel sent u s) : u.demand = s.demand := by
  cases ok with
  | start => rfl
  | head h | done h => exact h.size
  | payload h | body h => exact congrArg (· + _) h.size

theorem Rel.rank (ok : Rel sent u s) : u.rank = s.rank := by cases ok <;> rfl

theorem Rel.drain (ok : Rel sent u s) : Rel (sent++u.pending.toList) u.drain s := by
  cases ok with
  | start => exact .start
  | head h => exact .head h.emit
  | payload h => exact .payload h.emit
  | body h => exact .body h.emit
  | done h => exact .done h.emit

theorem Rel.space (ok : Rel sent u s) :
    u.stored.delivered = sent.length ∧ u.stored.tape.base.cells.size = min u.window sent.length ∧
    u.pending.size + sent.length = s.produced := by
  have size := ok.size
  rw [Bank.size] at size
  have mem : ∃ h, u.stored.Valid u.window sent h := by
    cases ok with
    | start => exact ⟨_,initial _⟩
    | head h | payload h | body h | done h => exact ⟨_,h⟩
  obtain ⟨_,valid⟩ := mem
  exact ⟨valid.2.1,valid.1.size.1,by unfold State.pending;rw [valid.2.1] at size;omega⟩

end RCompress.Brotli.Rolling
