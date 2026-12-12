import RCompress.Formats.Brotli.Stream

/-! Small-step semantics for interruption between byte fragments.
    Positions count bits from the beginning of the current stream. -/
namespace RCompress.Brotli.Resume
open Wire

inductive Stage where
  | start (ctx : ContextTables) (src : Sources) (extended : Bool)
  | head (e : Environment) (h : History)
  | payload (e : Environment) (h : History) (last : Bool) (kind : Kind)
  | body (e : Environment) (h : History) (last : Bool) (c : Coding)
      (s : Categories) (remaining : Nat)
  | done (h : History)

def after (e : Environment) (h : History) (last : Bool) :=
  if last then Stage.done h else .head e h

def Stage.produced : Stage → Nat
  | .start .. => 0
  | .head _ h | .payload _ h .. | .body _ h .. | .done h => h.bytes.size

/-- A declared block is charged in full before entering its payload. -/
def Stage.demand : Stage → Nat
  | .start .. => 0
  | .head _ h | .done h => h.bytes.size
  | .payload _ h last kind => h.bytes.size + (Header.mk last kind).size
  | .body _ h _ _ _ k => h.bytes.size + k

def Stage.rank : Stage → Nat
  | .payload .. => 1
  | .body _ _ _ _ s _ => s.rank + 1
  | _ => 0

theorem after_produced (e h last) : (after e h last).produced = h.bytes.size :=
  by cases last <;> rfl
theorem after_demand (e h last) : (after e h last).demand = h.bytes.size :=
  by cases last <;> rfl
theorem after_rank (e h last) : (after e h last).rank = 0 :=
  by cases last <;> rfl

inductive Step (pos : Nat) : Stage → Stage → Bits → Prop where
  | init {ctx src ext w a} : (window ext).accepts w a →
      Step pos (.start ctx src ext) (.head (environment ctx src w) {}) a
  | head {e h hd a} : header.accepts hd a →
      Step pos (.head e h) (.payload e h hd.last hd.kind) a
  | empty {e h last} :
      Step pos (.payload e h last .done) (after e h last) []
  | skip {e h last n raw a} : (alignedLiteral pos n).accepts raw a →
      Step pos (.payload e h last (.metadata n)) (after e h last) a
  | raw {e h last n xs a} : (alignedLiteral pos n).accepts xs a →
      Step pos (.payload e h last (.raw n)) (after e (h.put xs) last) a
  | codes {e h last c s n a} : (coding e.large).accepts (s,c) a →
      Step pos (.payload e h last (.coded n)) (.body e h last c s n) a
  | issue {e h last c s k op a next} : 0 < k → (plan e c s h k).accepts op a → op.sized →
      Applies e h op next → next.bytes.size ≤ h.bytes.size+k →
      Step pos (.body e h last c s k)
        (.body e next last c op.categories (k-(next.bytes.size-h.bytes.size))) a
  | close {e h last c s} : s.covered = true →
      Step pos (.body e h last c s 0) (after e h last) []

inductive Run : Nat → Stage → History → Bits → Prop where
  | stop {pos h} : Run pos (.done h) h []
  | next {pos s t a out b} : Step pos s t a → Run (pos+a.length) t out b →
      Run pos s out (a ++ b)

variable {pos : Nat} {s t : Stage} {h : History} {xs : Bits}

theorem Stage.le (s : Stage) : s.produced ≤ s.demand := by
  cases s <;> simp [produced,demand]

theorem Step.demand (h : Step pos s t xs) : s.demand ≤ t.demand := by
  cases h with
  | init | head => simp [Stage.demand]
  | empty | skip | close => rw [after_demand];simp [Stage.demand,Header.size]
  | raw raw =>
    have := raw.1
    rw [after_demand];simp [Stage.demand,History.put,Header.size]
    omega
  | codes => exact Nat.le_refl _
  | issue _ _ _ applies _ =>
    have := applies.grows
    simp only [Stage.demand]
    omega

theorem Step.grows (h : Step pos s t xs) : s.produced ≤ t.produced := by
  cases h with
  | init | head | codes => exact Nat.le_refl _
  | empty | skip | close | raw => rw [after_produced];simp [Stage.produced,History.put]
  | issue _ _ _ applies _ =>
    have := applies.grows
    simp only [Stage.produced]
    omega

theorem Step.stuck (h : Step pos s t []) (noBytes : ¬s.produced < t.produced)
    (noRank : ¬t.rank < s.rank) : s = t := by
  cases h with
  | init w => have := Grammar.run_append _ w [];contradiction
  | head hd => have := header_progress hd;contradiction
  | empty | skip | raw | close => rw [after_rank] at noRank;simp [Stage.rank] at noRank
  | codes cs => have := Grammar.run_append _ cs [];contradiction
  | issue _ cmd sized action _ =>
    have := action.grows
    simp only [Stage.produced] at noBytes
    simp only [Stage.rank] at noRank
    obtain ⟨rfl,alt⟩ := unchanged cmd action (by omega) sized
    rw [alt.resolve_right (by omega),Nat.sub_self,Nat.sub_zero]

theorem Run.bound (r : Run pos s h xs) : s.demand ≤ h.bytes.size := by
  induction r with
  | stop => exact Nat.le_refl _
  | next step _ ih => exact Nat.le_trans step.demand ih

end RCompress.Brotli.Resume
