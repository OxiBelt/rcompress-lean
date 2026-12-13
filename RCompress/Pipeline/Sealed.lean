import RCompress.Pipeline.Trailer

namespace RCompress.Envelope.Body
open Deflate LZ Wire

variable {τ : Type}

def deliver (p : Seal τ) (c : Streaming.Config) (s : τ) : Streaming.Reply → Result (Body τ)
  | .error why => .error (.data why)
  | .more out next => .more out (.active c next (p.update s out))
  | .done out k tail => (check k (p.trailer (p.update s out)) tail).add out

def feed (p : Seal τ) : Body τ → Bytes → Result (Body τ)
  | .trailer n expect,xs => check n expect xs
  | .active c state stamp,xs => deliver p c stamp (Streaming.feed c state xs)

def visible (p : Seal τ) (s : τ) : Flow.Reply Live.Control Bytes → Result Unit
  | .error why => .error (.data why)
  | .more out _ => .more out ()
  | .done out k tail => ((check (τ := τ) k (p.trailer (p.update s out)) tail).add out).view

theorem see (p : Seal τ) (c : Streaming.Config) (s : τ) (r : Streaming.Reply) :
    (deliver p c s r).view = visible p s r.observe := by cases r <;> rfl

theorem keep {p : Seal τ} {s t : Body τ} {xs out : Bytes} (ok : s.valid)
    (hit : feed p s xs = .more out t) : t.valid := by
  cases s with
  | trailer => exact check_keep ok hit
  | active c state stamp =>
    obtain ⟨h,valid⟩ := ok
    rw [feed] at hit
    cases pull : Streaming.feed c state xs with
    | error => rw [pull] at hit;contradiction
    | more fresh next =>
      rw [pull,deliver] at hit;cases hit
      exact ⟨_,(valid.continue_ok pull).1⟩
    | done fresh k tail =>
      rw [pull,deliver] at hit
      cases test : check (τ := τ) k (p.trailer (p.update stamp fresh)) tail with
      | more =>
        rw [test,Result.add] at hit;cases hit
        exact check_keep (p.size _) test
      | _ => rw [test] at hit;contradiction

theorem after_data (p : Seal τ) (c : Streaming.Config) (s : τ) (xs : Bytes)
    (r : Streaming.Reply) :
    deliver p c s (Flow.compose (Streaming.feed c) xs r) =
      (deliver p c s r).after (feed p) xs := by
  cases r with
  | error => rfl
  | done out k tail =>
    rw [Flow.compose,deliver,deliver,Result.add_after]
    exact congrArg (Result.add out) (check_more _ _ (by intros;rfl) _ _ _)
  | more out next =>
    rw [Flow.compose]
    conv => rhs;rw [deliver,Result.after,feed]
    cases Streaming.feed c next xs with
    | error => rfl
    | more part state => simp [Flow.Reply.prepend,deliver,Result.add,p.append]
    | done part k tail => rw [Flow.Reply.prepend,deliver,deliver,p.append,Result.add_more]

theorem balance {p : Seal τ} {s : Body τ} (ok : s.valid) (xs ys : Bytes) :
    (feed p s (xs++ys)).view = ((feed p s xs).after (feed p) ys).view := by
  cases s with
  | trailer n target =>
    exact congrArg Result.view (check_more n _ (by intros;rfl) target xs ys)
  | active c state stamp =>
    obtain ⟨_,live⟩ := ok
    have eq : (Streaming.feed c state (xs++ys)).observe =
        (Flow.compose (Streaming.feed c) ys (Streaming.feed c state xs)).observe :=
      Flow.two live.valid c.engine c.engine c.width c.width xs ys
    rw [feed,feed,← after_data,see,see,eq]

def processor (p : Seal τ) : Processor (Body τ) := ⟨feed p,valid,keep,balance⟩

def init (p : Seal τ) (c : Streaming.Config) (h : Bytes) (k : Nat) : Body τ :=
  .active c (Streaming.start c h k) p.init

theorem initial (p : Seal τ) (c : Streaming.Config) (h : Bytes) (k : Nat) :
    (init p c h k).valid := ⟨h,Streaming.start_ok ..⟩

end RCompress.Envelope.Body
