import RCompress.Pipeline.BrotliCommit

namespace RCompress.Brotli.Resume
open Wire

inductive Decision where
  | pause (current : Cursor)
  | more (t : Stage) (r : Bits)

def baseline (limit : Nat) (s : Stage) (bs : Bits) :=
  match read s bs with
  | none => Decision.pause ⟨s,bs⟩
  | some (t,r) =>
    if t.demand ≤ limit ∧ moves s t bs r then .more t r else .pause ⟨s,bs⟩

/-- Consume the history only after all rollback decisions. -/
def attempt (limit : Nat) (e : Environment) (h : History) (last : Bool) (c : Coding)
    (s : Categories) (k : Nat) (op : Instruction) (bs r : Bits) :=
  let stop := fun (_ : Unit) => Decision.pause ⟨.body e h last c s k,bs⟩
  if op.sized then
    match prepare e h.bytes.size k op with
    | none => stop ()
    | some effect =>
      let bytes := op.literals.length + effect.length
      let rest := k-bytes
      if h.bytes.size + bytes + rest ≤ limit ∧
          progress h.bytes.size (h.bytes.size+bytes) s op.categories bs r then
        let updated := effect.commit e (h.put op.literals)
        .more (.body e updated last c op.categories rest) r
      else stop ()
  else stop ()

def advance (limit : Nat) (s : Stage) (bs : Bits) : Decision :=
  match s with
  | .body e h last c cat (k+1) =>
    match (plan e c cat h (k+1)).run bs with
    | none => .pause ⟨s,bs⟩
    | some (op,r) => attempt limit e h last c cat (k+1) op bs r
  | _ => baseline limit s bs

variable {limit k : Nat} {e : Environment} {h : History} {last : Bool} {c : Coding}
  {s : Categories} {op : Instruction} {bs r : Bits}

theorem move_body (h next : History) (rest : Nat) :
    moves (.body e h last c s k) (.body e next last c op.categories rest) bs r =
      progress h.bytes.size next.bytes.size s op.categories bs r := by
  simp [moves,progress,Stage.rank,Stage.produced]

theorem attempt_eq (hit : (plan e c s h (k+1)).run bs = some (op,r)) :
    attempt limit e h last c s (k+1) op bs r =
      baseline limit (.body e h last c s (k+1)) bs := by
  simp only [baseline,read,readAt,readBody,Nat.succ_ne_zero,↓reduceIte,hit,
    Option.bind_eq_bind,Option.bind_some,handoff,← refine_issue,attempt]
  by_cases sized : op.sized
  · simp only [sized,↓reduceIte]
    cases prep : prepare e h.bytes.size (k+1) op with
    | none => rfl
    | some effect =>
      simp only [Option.map_some,Option.bind_some,Option.pure_def,move_body,
        Stage.demand,commit_size h prep,Nat.add_sub_cancel_left]
  · simp [sized]

theorem advance_eq (limit : Nat) (s : Stage) (bs : Bits) : advance limit s bs = baseline limit s bs := by
  cases s with
  | body e h last c cat n =>
    cases n with
    | zero => rfl
    | succ k =>
      simp only [advance]
      cases hit : (plan e c cat h (k+1)).run bs with
      | none =>
        simp only [baseline,read,readAt,readBody,Nat.succ_ne_zero,↓reduceIte,hit,
          Option.bind_eq_bind,Option.bind_none]
      | some pair =>
        obtain ⟨op,r⟩ := pair
        exact attempt_eq hit
  | _ => rfl

theorem advancing {s t : Stage} (h : advance limit s bs = .more t r) :
    read s bs = some (t,r) ∧ t.demand ≤ limit ∧ moves s t bs r = true := by
  rw [advance_eq,baseline] at h
  split at h
  next => contradiction
  next hit =>
    split at h
    next gate => cases h;exact ⟨hit,gate⟩
    next => contradiction

theorem paused {s : Stage} {old : Cursor} (h : advance limit s bs = .pause old) :
    pump limit s bs = old := by
  rw [advance_eq,baseline] at h
  split at h
  next miss => cases h;exact pump_none miss
  next hit =>
    split at h
    next => contradiction
    next gate => cases h;rw [pump_step hit,ite_eq_right gate]

def execute (limit : Nat) (s : Stage) (bs : Bits) : Cursor :=
  match _step : advance limit s bs with
  | .pause old => old
  | .more t r => execute limit t r
termination_by (limit-s.produced+bs.length,s.rank)
decreasing_by
  obtain ⟨hit,ok,progress⟩ := advancing _step
  exact shorter hit ok progress

theorem execute_eq (limit : Nat) (s : Stage) (bs : Bits) :
    execute limit s bs = pump limit s bs := by
  rw [execute]
  split
  next ended => exact (paused ended).symm
  next t r go =>
    obtain ⟨hit,ok,progress⟩ := advancing go
    rw [pump_more hit ok progress]
    exact execute_eq limit t r
termination_by (limit-s.produced+bs.length,s.rank)
decreasing_by apply shorter <;> assumption

def fastFeed (old : Cursor) (limit : Nat) (input : Bytes) :=
  execute limit old.stage (old.suffix ++ unpack input)

theorem fastFeed_eq (old : Cursor) (limit : Nat) (input : Bytes) :
    fastFeed old limit input = old.feed limit input := execute_eq ..

end RCompress.Brotli.Resume
