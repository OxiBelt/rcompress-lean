import RCompress.Formats.Zlib.ZlibMinimum

namespace RCompress.Zlib.Opening.Direct.Bare
open Wire

abbrev State := Option (Fin 8)

def embed : State → Phase
  | none => .first
  | some e => .flags e

def drop : Gate Phase Settings → Gate State Settings
  | .need .first => .need none
  | .need (.flags e) => .need (some e)
  | .need (.identifier ..) => .reject
  | .accept s => .accept s
  | .reject => .reject

def includeGate : Gate State Settings → Gate Phase Settings
  | .need s => .need (embed s)
  | .accept s => .accept s
  | .reject => .reject

def scanner : Scanner State Settings where
  start := .need none
  next s b := drop ((reader none).next (embed s) b)

theorem stays (s : State) (b : UInt8) :
    includeGate (scanner.next s b) = (reader none).next (embed s) b := by
  cases s with
  | none =>
    change includeGate (drop (cmf b)) = cmf b
    unfold cmf;split <;> rfl
  | some e =>
    change includeGate (drop (checkFlag none e b)) = checkFlag none e b
    rw [checkFlag]
    split
    · unfold enter;split <;> rfl
    · rfl

theorem scan_eq (q : Gate State Settings) (xs : Bytes) :
    scanner.fromState q xs = (reader none).fromState (includeGate q) xs := by
  induction xs generalizing q with
  | nil => cases q <;> rfl
  | cons b bs ih =>
    cases q with
    | need s =>
      rw [Scanner.need_eq,ih,stays]
      rfl
    | _ => rfl

theorem equally : scanner.read = (Opening.scanner none).read :=
  Eq.trans (show scanner.read = (Direct.scanner none).read from
    funext (scan_eq scanner.start)) (same none)

def pre : State → Bytes
  | none => []
  | some e => [lead e]

theorem reached (s : State) :
    (reader none).feed (reader none).start (pre s) = (.need (embed s),[]) := by
  cases s with
  | none => rfl
  | some e =>
    change (reader none).feed (cmf (lead e)) [] = _
    rw [cmf_lead];rfl

theorem separated : Witnesses (reader none).read pre := by
  have link (s : State) (xs : Bytes) :
      (reader none).read (pre s++xs) = (reader none).fromState (.need (embed s)) xs := by
    rw [Scanner.read,Scanner.continuation,reached];rfl
  have short (b : UInt8) : (reader none).fromState (.need .first) [b] = none := by
    change (reader none).fromState (cmf b) [] = _
    unfold cmf;split <;> rfl
  constructor
  · intro s;rw [Scanner.read,Scanner.fromState,reached];rfl
  · intro s
    cases s with
    | none =>
      refine ⟨[lead 0,flagByte 0 false],⟨0,false⟩,?_⟩
      rw [link]
      change (reader none).fromState (cmf (lead 0)) [flagByte 0 false] = _
      rw [cmf_lead];exact acceptsFlag ..
    | some e => exact ⟨_,_,(link _ _).trans (acceptsFlag none e)⟩
  · intro a b eq
    have all (xs) := (link a xs).symm.trans ((eq xs).trans (link b xs))
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some e => cases ((short _).symm.trans ((all _).trans (acceptsFlag none e)))
    | some e =>
      cases b with
      | none => cases ((short _).symm.trans ((all _).symm.trans (acceptsFlag none e)))
      | some f => exact congrArg some (exponent none _ ((all _).trans (acceptsFlag none f)))

def numbering := (Numbering.numbers 8 (by decide)).optional

theorem sufficient (s : State) : numbering.rank s < 2^4 :=
  Nat.lt_of_lt_of_le (numbering.bound s) (by decide)

theorem necessary {σ : Type} (p : Scanner σ Settings)
    (exact : p.read = (Opening.scanner none).read)
    (n : Nat) (code : σ → Nat) (inj : ∀ x y, code x = code y → x = y) (fits : ∀ x, code x < n) :
    9 ≤ n := separated.minimum numbering p (exact.trans (same none).symm) n code inj fits

end RCompress.Zlib.Opening.Direct.Bare
