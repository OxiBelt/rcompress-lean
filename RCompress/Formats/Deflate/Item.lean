import RCompress.Formats.Alphabet
import RCompress.Formats.Deflate.Fixed

namespace RCompress.Deflate
open Wire LZ

def fixedLL : Alphabet where
  shape := FixedSymbol
  active := (· < 288)
  word := fixedWord
  parse := fixedRead
  encoding := fixed_encoding
  reading := fixed_exact
  progress := by
    intro s _
    simp only [fixedWord, high_length, symbolWidth]
    split <;> first | omega | (split <;> first | omega | (split <;> omega))

def fixedD := uniform 5 (by decide)

/-- None represents the end-of-block leaf. -/
abbrev Item := Option Token

inductive ItemSpec (ll dd : Alphabet) : Item → Bits → Prop where
  | stop {b} : ll.shape 256 b → ItemSpec ll dd none b
  | lit {x : UInt8} {b} : ll.shape x.toNat b → ItemSpec ll dd (some (.lit x)) b
  | copy {d n i j bl el bd ed} : ll.shape (257 + i) bl →
      Band.Extra lengths i n el → dd.shape j bd → Band.Extra offsets j d ed →
      ItemSpec ll dd (some (.copy d n)) (bl ++ el ++ bd ++ ed)

def permitted (ll dd : Alphabet) : Item → Prop
  | none => ll.active 256
  | some (.lit x) => ll.active x.toNat
  | some (.copy d n) =>
    3 ≤ n ∧ n ≤ 258 ∧ 1 ≤ d ∧ d ≤ 32768 ∧
    ll.active (lengthSymbol n) ∧ dd.active (Band.find d offsets)

def emit (ll dd : Alphabet) : Item → Bits
  | none => ll.word 256
  | some (.lit x) => ll.word x.toNat
  | some (.copy d n) =>
    ll.word (lengthSymbol n) ++ Band.tailBits lengths n ++
    dd.word (Band.find d offsets) ++ Band.tailBits offsets d

variable {ll dd : Alphabet} {i : Item} {bs rest : Bits}

theorem item_encoding : ItemSpec ll dd i bs ↔ permitted ll dd i ∧ bs = emit ll dd i := by
  constructor
  · intro spec
    cases spec with
    | stop code => exact ll.encoding.mp code
    | lit code => exact ll.encoding.mp code
    | copy l el d ed =>
      obtain ⟨lo, hi, rfl, rfl⟩ := (Band.extra_iff lengths_valid).mp el
      obtain ⟨small, big, rfl, rfl⟩ := (Band.extra_iff distances_valid).mp ed
      obtain ⟨hl, rfl⟩ := ll.encoding.mp l
      obtain ⟨hd, rfl⟩ := dd.encoding.mp d
      exact ⟨⟨lo, by omega, small, by omega, hl, hd⟩, rfl⟩
  · rintro ⟨ok, rfl⟩
    match i with
    | none => exact .stop (ll.encoding.mpr ⟨ok, rfl⟩)
    | some (.lit _) => exact .lit (ll.encoding.mpr ⟨ok, rfl⟩)
    | some (.copy _ _) =>
      obtain ⟨lo, hi, small, big, hl, hd⟩ := ok
      exact .copy (ll.encoding.mpr ⟨hl, rfl⟩)
        ((Band.extra_iff lengths_valid).mpr ⟨lo, by omega, rfl, rfl⟩)
        (dd.encoding.mpr ⟨hd, rfl⟩)
        ((Band.extra_iff distances_valid).mpr ⟨small, by omega, rfl, rfl⟩)

theorem emit_pos (ok : permitted ll dd i) : 0 < (emit ll dd i).length := by
  match i with
  | none => exact ll.progress ok
  | some (.lit _) => exact ll.progress ok
  | some (.copy _ _) =>
    have := ll.progress ok.2.2.2.2.1
    simp only [emit, List.length_append]
    omega

def readItem (ll dd : Alphabet) (bs : Bits) : Option (Item × Bits) := do
  let (sym, r) ← ll.parse bs
  if sym < 256 then return (some (.lit (UInt8.ofNat sym)), r)
  if sym = 256 then return (none, r)
  let (n, r) ← Band.parse lengths (sym-257) r
  let (idx, r) ← dd.parse r
  let (d, r) ← Band.parse offsets idx r
  return (some (.copy d n), r)

theorem readItem_sound (eq : readItem ll dd bs = some (i,rest)) :
    permitted ll dd i ∧ bs = emit ll dd i ++ rest := by
  simp only [readItem, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Prod.exists, Alphabet.parse_iff] at eq
  obtain ⟨s, r, ⟨active, rfl⟩, eq⟩ := eq
  by_cases literal : s < 256
  · simp only [literal, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    simp only [permitted, emit, UInt8.toNat_ofNat', Nat.mod_eq_of_lt literal, active, and_self]
  by_cases stop : s = 256
  · simp [stop] at eq
    obtain ⟨rfl, rfl⟩ := eq
    subst s
    exact ⟨active, rfl⟩
  simp only [literal, stop, ↓reduceIte, Option.bind_eq_some_iff, Prod.exists,
    Alphabet.parse_iff, Band.parse_iff lengths_valid, Band.parse_iff distances_valid,
    Option.some.injEq, Prod.mk.injEq] at eq
  obtain ⟨n, _, ⟨lo, hi, idx, rfl⟩, _, _, ⟨hd, rfl⟩, _, _, ⟨small, big, rfl, rfl⟩, rfl, rfl⟩ := eq
  have sym : s = lengthSymbol n := by unfold lengthSymbol; omega
  subst s
  exact ⟨⟨lo, by omega, small, by omega, active, hd⟩, by simp [emit]⟩

theorem readItem_emit (ok : permitted ll dd i) (rest : Bits) :
    readItem ll dd (emit ll dd i ++ rest) = some (i, rest) := by
  match i with
  | none =>
    have h : ll.active 256 := ok
    simp [readItem, emit, ll.parse_word h]
  | some (.lit x) =>
    have h : ll.active x.toNat := ok
    have lt : x.toNat < 256 := x.toNat_lt
    simp [readItem, emit, ll.parse_word h, lt]
  | some (.copy d n) =>
    obtain ⟨lo, hi, small, big, hl, hd⟩ := ok
    have nl : ¬ lengthSymbol n < 256 := by unfold lengthSymbol; omega
    have ns : lengthSymbol n ≠ 256 := by unfold lengthSymbol; omega
    have le (r : Bits) : Band.parse lengths (lengthSymbol n - 257)
        (Band.tailBits lengths n ++ r) = some (n,r) :=
      (Band.parse_iff lengths_valid).mpr ⟨lo, by omega, by simp [lengthSymbol], rfl⟩
    have de : Band.parse offsets (Band.find d offsets)
        (Band.tailBits offsets d ++ rest) = some (d,rest) :=
      (Band.parse_iff distances_valid).mpr ⟨small, by omega, rfl, rfl⟩
    simp [emit, readItem, ll.parse_word hl, nl, ns, le, dd.parse_word hd, de]

theorem readItem_exact (ll dd : Alphabet) : Exact (readItem ll dd) (ItemSpec ll dd) := by
  intro bs i rest
  constructor
  · intro h
    obtain ⟨ok, rfl⟩ := readItem_sound h
    exact ⟨_, item_encoding.mpr ⟨ok, rfl⟩, rfl⟩
  · rintro ⟨front, ok, rfl⟩
    obtain ⟨p, rfl⟩ := item_encoding.mp ok
    exact readItem_emit p rest

end RCompress.Deflate
