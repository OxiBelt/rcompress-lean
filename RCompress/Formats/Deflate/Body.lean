import RCompress.Formats.Deflate.Item
import RCompress.Reference.Stream

namespace RCompress.Deflate
open Wire LZ

/-- Parsing the Huffman payload stops at the first end-of-block code. -/
inductive BodySpec (ll dd : Alphabet) : List Token → Bits → Prop where
  | endCode {bits} : ItemSpec ll dd none bits → BodySpec ll dd [] bits
  | next {t ts a b} : ItemSpec ll dd (some t) a → BodySpec ll dd ts b →
      BodySpec ll dd (t :: ts) (a ++ b)

def Ready (ll dd : Alphabet) (ts : List Token) :=
  permitted ll dd none ∧ ∀ t ∈ ts, permitted ll dd (some t)

def body (ll dd : Alphabet) : List Token → Bits
  | [] => emit ll dd none
  | t :: ts => emit ll dd (some t) ++ body ll dd ts

def readBody (ll dd : Alphabet) : Nat → Reader (List Token)
  | 0, _ => none
  | fuel + 1, bs => do
    let (item, rest) ← readItem ll dd bs
    match item with
    | none => return ([], rest)
    | some t =>
      let (ts, tail) ← readBody ll dd fuel rest
      return (t :: ts, tail)

variable {ll dd : Alphabet} {h out : Bytes} {ts : List Token} {t : Token}
  {bs rest : Bits} {fuel k : Nat}

theorem ready_cons : Ready ll dd (t :: ts) ↔ permitted ll dd (some t) ∧ Ready ll dd ts := by
  simp only [Ready, List.forall_mem_cons]
  exact ⟨fun ⟨a,b,c⟩ => ⟨b,a,c⟩, fun ⟨b,a,c⟩ => ⟨a,b,c⟩⟩

theorem body_encoding : BodySpec ll dd ts bs ↔ Ready ll dd ts ∧ bs = body ll dd ts := by
  constructor
  · intro spec
    induction spec with
    | endCode item =>
      obtain ⟨ok, rfl⟩ := item_encoding.mp item
      exact ⟨⟨ok, by simp⟩, rfl⟩
    | next item _ ih =>
      obtain ⟨ok, rfl⟩ := item_encoding.mp item
      obtain ⟨tail, rfl⟩ := ih
      exact ⟨ready_cons.mpr ⟨ok, tail⟩, rfl⟩
  · rintro ⟨ok, rfl⟩
    induction ts with
    | nil => exact .endCode (item_encoding.mpr ⟨ok.1, rfl⟩)
    | cons t ts ih =>
      obtain ⟨head, tail⟩ := ready_cons.mp ok
      exact .next (item_encoding.mpr ⟨head, rfl⟩) (ih tail)

theorem body_progress (ok : Ready ll dd ts) : ts.length < (body ll dd ts).length := by
  induction ts with
  | nil => exact emit_pos ok.1
  | cons t ts ih =>
    obtain ⟨head, tail⟩ := ready_cons.mp ok
    have := emit_pos head
    have := ih tail
    rw [body, List.length_append, List.length_cons]
    omega

theorem readBody_sound (eq : readBody ll dd fuel bs = some (ts,rest)) :
    Ready ll dd ts ∧ bs = body ll dd ts ++ rest ∧ ts.length < fuel := by
  induction fuel generalizing ts bs with
  | zero => contradiction
  | succ fuel ih =>
    rw [readBody] at eq
    obtain ⟨⟨item, next⟩, head, run⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨ok, rfl⟩ := readItem_sound head
    cases item with
    | none =>
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      exact ⟨⟨ok, by simp⟩, rfl, Nat.zero_lt_succ _⟩
    | some t =>
      obtain ⟨⟨us, tail⟩, follow, done⟩ := Option.bind_eq_some_iff.mp run
      cases done
      obtain ⟨ready, rfl, len⟩ := ih follow
      exact ⟨ready_cons.mpr ⟨ok, ready⟩, by simp [body], Nat.succ_lt_succ len⟩

theorem readBody_emit (ok : Ready ll dd ts) (bound : ts.length < fuel) (rest : Bits) :
    readBody ll dd fuel (body ll dd ts ++ rest) = some (ts, rest) := by
  induction ts generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ _ => simp [body, readBody, readItem_emit ok.1]
  | cons t ts ih =>
    obtain ⟨head, tail⟩ := ready_cons.mp ok
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [body, List.append_assoc, readBody, readItem_emit head,
        Option.bind_eq_bind, Option.bind_some, ih tail (Nat.lt_of_succ_lt_succ bound)]
      rfl

def Compressed (ll dd : Alphabet) (h out : Bytes) (bs : Bits) : Prop :=
  ∃ ts, BodySpec ll dd ts bs ∧ Expands limits h ts out

/-- Bound token materialization by the caller's remaining output credit
    plus one symbol for the terminator. The block boundary still belongs
    to the outer parser. -/
def readCompressed (ll dd : Alphabet) (h : Bytes) (k : Nat) (bs : Bits) :
    Option (Bytes × Bits) := do
  let (ts, rest) ← readBody ll dd (k+1) bs
  let (out, _) ← (feed limits (start limits h k) ts).toOption
  return (out, rest)

theorem compressed_iff :
    readCompressed ll dd h k bs = some (out,rest) ↔
      out.length ≤ k ∧ ∃ front, Compressed ll dd h out front ∧ bs = front ++ rest := by
  constructor
  · intro run
    obtain ⟨⟨xs, r⟩, bodyEq, done⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨ready, rfl, _⟩ := readBody_sound bodyEq
    obtain ⟨⟨o, state⟩, fed, e⟩ := Option.bind_eq_some_iff.mp done
    cases e
    have fed' : feed limits (start limits h k) xs = .ok (out,state) := by
      cases he : feed limits (start limits h k) xs <;> simp [he, Except.toOption] at fed ⊢
      exact fed
    obtain ⟨decoded, bound, _⟩ := feed_iff.mp fed'
    exact ⟨bound, _, ⟨_, body_encoding.mpr ⟨ready,rfl⟩, decoded⟩, rfl⟩
  · rintro ⟨bound, _, ⟨xs, spec, decoded⟩, rfl⟩
    obtain ⟨ready, rfl⟩ := body_encoding.mp spec
    have fuel : xs.length < k + 1 := Nat.lt_succ_of_le (Nat.le_trans decoded.progress bound)
    have fed := (feed_iff (k := k)).mpr ⟨decoded, bound, rfl⟩
    simp [readCompressed, readBody_emit ready fuel, fed, Except.toOption]

theorem fixed_permitted {a : Bytes} (ok : Step limits h t a) :
    permitted fixedLL fixedD (some t) := by
  cases t with
  | lit x =>
    have : x.toNat < 256 := x.toNat_lt
    change x.toNat < 288
    omega
  | copy d n =>
    have r : d ≤ 32768 ∧ 0 < n ∧ 3 ≤ n ∧ n ≤ 258 := ok.1
    have hd : 0 < d := ok.2.2.1
    have len := length_range r.2.2.1 r.2.2.2
    have dist := distance_range hd r.1
    exact ⟨r.2.2.1, r.2.2.2, hd, r.1, show lengthSymbol n < 288 by omega,
      show Band.find d offsets < 32 by omega⟩

theorem fixed_ready (ok : Expands limits h ts out) : Ready fixedLL fixedD ts := by
  induction ok with
  | nil => exact ⟨show 256 < 288 by decide, by simp⟩
  | cons step _ ih => exact ready_cons.mpr ⟨fixed_permitted step, ih⟩

theorem fixed_body_length (ts : List Token) (w : Nat) :
    (body fixedLL fixedD ts).length = (bill (directCharge fixedPrice w) ts).bits + 7 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [body, List.length_append, ih, bill]
    cases t <;> simp [emit, fixedLL, fixedD, uniform, Band.tailBits, fixedWord, fixedPrice,
      directCharge, Cost.thenDo, Nat.add_assoc]

end RCompress.Deflate
