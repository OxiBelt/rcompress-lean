import RCompress.Formats.Container.TileAnchored

namespace RCompress.Container.Tiles.Packets

inductive Phase where
  | ready | tag | kind | flag
  deriving Repr, BEq, DecidableEq

def Phase.bytes : Phase → Bytes
  | .ready => []
  | .tag => [3]
  | .kind => [3,2]
  | .flag => [3,2,0]

inductive State where
  | header (x : UInt8) (rest : Bytes)
  | stream (z : Register.Live) (p : Phase)
  deriving Repr, BEq

def enter : Bytes → State
  | [] => .stream Register.start .ready
  | x::xs => .header x xs

def start (c : Convention) := enter (initial c [])

def emit (z : Register.Live) (t : Tile) :=
  (Register.take z t).map (fun w => State.stream w .ready)

def step : State → UInt8 → Option State
  | .header x xs, b => if b = x then some (enter xs) else none
  | .stream z .ready, b =>
    if b = 0 then emit z none
    else if b = 3 ∧ z.extent+4 ≤ 103 then some (.stream z .tag)
    else none
  | .stream z .tag, b => if b = 2 then some (.stream z .kind) else none
  | .stream z .kind, b => if b = 0 then some (.stream z .flag) else none
  | .stream z .flag, b =>
    if b = 0 then emit z (some false)
    else if b = 1 then emit z (some true)
    else none

def finish : State → Option Aggregate.Mixed
  | .stream z .ready => some (Aggregate.finish z)
  | _ => none

def consume (c : Convention) (xs : Bytes) := xs.foldlM step (start c)
def parse (c : Convention) (xs : Bytes) := (consume c xs).bind finish

def Valid (c : Convention) (xs : Bytes) : State → Prop
  | .header x rest => xs ++ x::rest = initial c []
  | .stream z p =>
    ∃ ts, Register.save ts = some z ∧ xs = initial c ts ++ p.bytes ∧
      (p = .ready ∨ z.extent+4 ≤ 103)

variable {c : Convention} {xs : Bytes} {z : Register.Live} {y : State}

theorem header {rest : Bytes} (ok : xs ++ rest = initial c []) :
    Valid c xs (enter rest) := by
  cases rest with
  | nil =>
    rw [List.append_nil] at ok
    exact ⟨[],rfl,by simpa [Phase.bytes] using ok,.inl rfl⟩
  | cons => exact ok

theorem append (ts : Word) (t : Tile) :
    initial c (ts++[t]) = initial c ts ++ Scanner.bytes t := by
  rw [Scanner.emitted c (ts++[t]),Scanner.emitted c ts]
  simp [Scanner.raw,List.flatMap_append]

theorem emit_ok {ts : Word} {t : Tile} (live : Register.save ts = some z)
    (ok : emit z t = some y) :
    Valid c (initial c ts ++ Scanner.bytes t) y := by
  obtain ⟨u,next,rfl⟩ := Option.map_eq_some_iff.mp ok
  have h : Register.save (ts++[t]) = some u := by
    rw [Register.save,List.foldlM_append]
    rw [Register.save] at live
    simp [live,next]
  exact ⟨_,h,by rw [append];simp [Phase.bytes],.inl rfl⟩

end RCompress.Container.Tiles.Packets

namespace RCompress.Container.Tiles.Packets

variable {c : Convention} {xs : Bytes} {st y : State} {b : UInt8}

theorem extend (seen : Valid c xs st) (hit : step st b = some y) :
    Valid c (xs++[b]) y := by
  cases st with
  | header x rest =>
    change xs ++ x::rest = _ at seen
    rw [step] at hit
    split at hit
    next eq =>
      cases hit;subst b
      exact header (by simpa using seen)
    next => contradiction
  | stream z p =>
    obtain ⟨ts,live,rfl,cap⟩ := seen
    rw [List.append_assoc]
    cases p with
    | ready =>
      rw [step] at hit
      split at hit
      next eq =>
        subst b
        exact emit_ok (t := none) live hit
      next =>
        split at hit
        next h => cases hit;exact ⟨_,live,by rw [h.1];rfl,.inr h.2⟩
        next => contradiction
    | tag =>
      rw [step] at hit
      split at hit
      next h => cases hit;exact ⟨_,live,by rw [h];rfl,.inr (by simpa using cap)⟩
      next => contradiction
    | kind =>
      rw [step] at hit
      split at hit
      next h => cases hit;exact ⟨_,live,by rw [h];rfl,.inr (by simpa using cap)⟩
      next => contradiction
    | flag =>
      rw [step] at hit
      split at hit
      next eq => subst b;exact emit_ok (t := some false) live hit
      next =>
        split at hit
        next eq => subst b;exact emit_ok (t := some true) live hit
        next => contradiction

theorem invariant (seen : Valid c xs st) {ys : Bytes} (ok : ys.foldlM step st = some y) :
    Valid c (xs++ys) y := by
  induction ys generalizing st xs with
  | nil =>
    simp only [List.foldlM_nil,Option.pure_def] at ok
    cases ok;simpa using seen
  | cons b ys ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨v,hit,run⟩ := Option.bind_eq_some_iff.mp ok
    simpa using ih (extend seen hit) run

theorem sound (ok : consume c xs = some y) : Valid c xs y :=
  invariant (xs := []) (header (rest := initial c []) rfl) ok

theorem limit (ok : consume c xs = some y) : xs.length ≤ 112 := by
  have h := sound ok
  cases y with
  | header x rest =>
    have len := congrArg List.length h
    rw [List.length_append,List.length_cons,equal_length,span] at len
    omega
  | stream z p =>
    obtain ⟨ts,live,rfl,cap⟩ := h
    obtain ⟨size,le,_⟩ := Register.output live
    rw [List.length_append,equal_length]
    cases p <;> simp [Phase.bytes] at cap ⊢ <;> omega

end RCompress.Container.Tiles.Packets

namespace RCompress.Container.Tiles.Packets

theorem open_header (xs : Bytes) :
    xs.foldlM step (enter xs) = some (.stream Register.start .ready) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.foldlM_cons,enter,step,ite_eq_left rfl]
    exact ih

theorem single {z u : Register.Live} {t : Tile} (ok : Register.take z t = some u) :
    (Scanner.bytes t).foldlM step (.stream z .ready) = some (.stream u .ready) := by
  cases t with
  | none => simp [Scanner.bytes,step,emit,ok]
  | some b =>
    have cap : z.extent+4 ≤ 103 := by
      rw [Register.take] at ok
      split at ok
      next yes => exact yes
      next => contradiction
    cases b <;> simp [Scanner.bytes,step,emit,cap,ok]

theorem chunk {ts : Word} {z u : Register.Live} (ok : ts.foldlM Register.take z = some u) :
    (Scanner.raw ts).foldlM step (.stream z .ready) = some (.stream u .ready) := by
  induction ts generalizing z with
  | nil => simp at ok;rw [ok];rfl
  | cons t ts ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨v,hit,done⟩ := Option.bind_eq_some_iff.mp ok
    rw [Scanner.raw,List.flatMap_cons,List.foldlM_append,single hit]
    exact ih done

theorem recognized (c : Convention) {ts : Word} {z : Register.Live}
    (ok : Register.save ts = some z) :
    consume c (initial c ts) = some (.stream z .ready) := by
  rw [consume,Scanner.emitted c ts,start,List.foldlM_append,open_header]
  exact chunk ok

theorem success (c : Convention) {ts : Word} {z : Register.Live}
    (ok : Register.save ts = some z) :
    Aggregate.encode c (initial c ts) = some (Aggregate.finish z) := by
  have le := (Register.output ok).2.1
  rw [(Register.output ok).1] at le
  rw [Aggregate.encode,equal_length,ite_eq_left (by omega),Scanner.intro_bytes]
  rw [Register.save] at ok
  rw [ok];rfl

theorem iff {c : Convention} {xs : Bytes} {v : Aggregate.Mixed} :
    parse c xs = some v ↔ Aggregate.encode c xs = some v := by
  constructor
  · intro hit
    obtain ⟨y,live,yes⟩ := Option.bind_eq_some_iff.mp hit
    have seen := sound live
    cases y with
    | header => contradiction
    | stream z p =>
      cases p with
      | ready =>
        cases yes
        obtain ⟨ts,w,eq,_⟩ := seen
        simp only [Phase.bytes,List.append_nil] at eq
        rw [eq];exact success c w
      | _ => contradiction
  · intro good
    obtain ⟨ts,rfl,small,_⟩ := Aggregate.source_of good
    have ok : Register.save ts = some (Register.expected ts.reverse) := by
      rw [Register.fits,ite_eq_left small]
    rw [success c ok] at good
    cases good
    rw [parse,recognized c ok];rfl

theorem exact (c : Convention) (xs : Bytes) :
    parse c xs = Aggregate.encode c xs := by
  cases h : parse c xs with
  | some v => exact (iff.mp h).symm
  | none =>
    cases hit : Aggregate.encode c xs with
    | none => rfl
    | some v => rw [iff.mpr hit] at h;contradiction

end RCompress.Container.Tiles.Packets

namespace RCompress.Container.Tiles.Packets

def feed (st : State) (xs : Bytes) := xs.foldlM step st

def packets (c : Convention) (ps : List Bytes) :=
  (ps.foldlM feed (start c)).bind finish

theorem flattened (ps : List Bytes) (st : State) :
    ps.foldlM feed st = ps.flatten.foldlM step st := by
  induction ps generalizing st with
  | nil => rfl
  | cons xs ps ih =>
    rw [List.foldlM_cons,List.flatten_cons,List.foldlM_append,feed]
    simp only [ih]

theorem correct (c : Convention) (ps : List Bytes) :
    packets c ps = Aggregate.encode c ps.flatten := by
  rw [packets,flattened,← exact];rfl

theorem inverse {ps : List Bytes} {c : Convention} {v : Aggregate.Mixed}
    (ok : packets c ps = some v) (b f : Nat) :
    (Aggregate.Anchors.cached b f v).map (initial c) = some ps.flatten := by
  rw [correct] at ok
  exact Aggregate.Anchors.inverse ok b f

theorem too_long (c : Convention) {xs : Bytes} (big : 112 < xs.length) :
    consume c xs = none := by
  cases hit : consume c xs with
  | none => rfl
  | some => have := limit hit;omega

theorem early (c : Convention) {ts : Word} {z : Register.Live}
    (hit : Register.save ts = some z) (full : 100 ≤ z.extent) :
    consume c (initial c ts ++ [3]) = none := by
  have first := recognized c hit
  rw [consume] at first
  rw [consume,List.foldlM_append,first]
  simp [step];omega

end RCompress.Container.Tiles.Packets
