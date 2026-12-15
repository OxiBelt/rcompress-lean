import RCompress.Experiments.OptionalHeaders
import RCompress.Formats.Gzip.GzipStream
import RCompress.Formats.Gzip.HeaderPairBound

namespace RCompress.Gzip.Resume.Narrow
open Wire Skip

/-- After optional-field presence is known, the number of remaining
    strings captures all decisions relevant to a payload-only reader. -/
abbrev Tail := Fin 3 × Stamp

def remaining (a b : Bool) : Fin 3 :=
  ⟨a.toNat+b.toNat,by cases a <;> cases b <;> decide⟩

def project (x : Info) : Tail :=
  (remaining (x.flags.toNat.testBit 3) (x.flags.toNat.testBit 4),x.crc)

def bump (x : Tail) (b : UInt8) : Tail := (x.1,tick x.2 b)

theorem bump_eq (x : Tail) (xs : Bytes) :
    xs.foldl bump x = (x.1,fold x.2 xs) := by
  induction xs generalizing x with
  | nil => rfl
  | cons b bs ih => exact ih (bump x b)

def withLength (x : Tail) := Scanner.fixed 2 (fun bs => (Skip.count bs).map (x,·))

theorem withLength_eq (x : Tail) (xs : Bytes) :
    (withLength x).read xs = (xlen.read xs).map fun (n,r) => ((x,n),r) := by
  rw [withLength,xlen,Scanner.read_fixed,Scanner.read_fixed]
  split
  · cases Skip.count (xs.take 2) <;> rfl
  · rfl

def portion : Relay (Fin 65535 × Tail) (Tail × Fin 65536) Tail where
  enter v := Scanner.pending v.2.val (v.1.1,fold v.1.2 (little 2 v.2.val))
    (Nat.le_of_lt_succ v.2.isLt)
  next t b := Scanner.pending t.1.val (bump t.2 b) (Nat.le_of_lt t.1.isLt)

def extraPart := (Relay.localize withLength).seq portion

theorem extraPart_eq (x : Tail) (xs : Bytes) :
    extraPart.read x xs = ((extra true x.2).read xs).map fun (c,r) => ((x.1,c),r) := by
  rw [extraPart,Relay.read_seq,Relay.local_read,withLength_eq,extra,Scanner.read_optional,
    ite_eq_left rfl,Scanner.read_bind]
  cases xlen.read xs with
  | none => rfl
  | some value =>
    obtain ⟨n,r⟩ := value
    change (Scanner.counted bump n.val (x.1,fold x.2 (little 2 n.val))
      (Nat.le_of_lt_succ n.isLt)).read r =
      ((Scanner.counted tick n.val (fold x.2 (little 2 n.val)) (Nat.le_of_lt_succ n.isLt)).read r).map _
    have combined {α} (f : α → UInt8 → α) (init : α) :
        (Scanner.counted f n.val init (Nat.le_of_lt_succ n.isLt)).read r =
        if n.val ≤ r.length then some ((r.take n.val).foldl f init,r.drop n.val) else none :=
      Scanner.count_from f n.val init (Nat.le_of_lt_succ n.isLt) n.val init (Nat.le_of_lt_succ n.isLt) r
    rw [combined,combined]
    split
    · rw [bump_eq];rfl
    · rfl

def route : Relay ((Tail × Scanner.Shelf 2) ⊕ (Fin 65535 × Tail)) Info Tail where
  enter x := if x.flags.toNat.testBit 2 then extraPart.enter (project x) else .accept (project x)
  next := extraPart.next

theorem route_eq (x : Info) (xs : Bytes) :
    route.read x xs = ((extra (x.flags.toNat.testBit 2) x.crc).read xs).map
      fun (c,r) => (((project x).1,c),r) := by
  cases enabled : x.flags.toNat.testBit 2 with
  | true =>
    have eq : route.scanner x = extraPart.scanner (project x) := by
      simp [Relay.scanner,route,enabled]
    rw [Relay.read,eq,← Relay.read,extraPart_eq]
    rfl
  | false =>
    have start : (route.scanner x).start = .accept (project x) := by
      simp [Relay.scanner,route,enabled]
    rw [Relay.read,Scanner.read,start,Scanner.accept_eq]
    simp [extra,Scanner.read_optional,project]

end RCompress.Gzip.Resume.Narrow

namespace RCompress.Gzip.Resume.Narrow
open Wire Skip

def string : Relay Tail Tail Tail where
  enter x := .need x
  next x b := if b = 0 then .accept (bump x b) else .need (bump x b)

def optional (use : Fin 3 → Bool) :=
  Relay.optional (fun x : Tail => use x.1) string

theorem string_eq (x : Tail) (xs : Bytes) :
    string.read x xs = ((text true x.2).read xs).map fun (c,r) => ((x.1,c),r) := by
  apply Option.ext
  rintro ⟨y,tail⟩
  change (Scanner.throughZero bump x).fromState (.need x) xs = some (y,tail) ↔ _
  rw [Scanner.zero_from,Option.map_eq_some_iff]
  constructor
  · rintro ⟨v,ok,rfl,rfl⟩
    rw [bump_eq]
    exact ⟨(_,tail),text_ok.mpr ⟨v,ok,by simp [textBytes],rfl⟩,rfl⟩
  · rintro ⟨⟨c,r⟩,hit,eq⟩
    obtain ⟨v,ok,rfl,rfl⟩ := text_ok.mp hit
    cases eq
    exact ⟨v,ok,(bump_eq x (v++[0])).symm,by simp [textBytes]⟩

theorem field_eq (use : Fin 3 → Bool) (x : Tail) (xs : Bytes) :
    (optional use).read x xs =
      ((text (use x.1) x.2).read xs).map fun (c,r) => ((x.1,c),r) := by
  rw [optional,Relay.optional_read]
  dsimp only
  cases hit : use x.1 with
  | true => exact string_eq ..
  | false => simp [text,Scanner.read_optional]

def pair := (optional (· == 2)).seq (optional (· != 0))

theorem pair_eq (a b : Bool) (c : Stamp) (xs : Bytes) :
    pair.read (remaining a b,c) xs =
      (((text a c).bind (text b)).read xs).map fun (z,r) => ((remaining a b,z),r) := by
  rw [pair,Relay.read_seq,field_eq,Scanner.read_bind]
  have missing (s : Stamp) (data : Bytes) : (text false s).read data = some (s,data) := by
    simp [text,Scanner.read_optional]
  cases a <;> cases b <;> simp [field_eq,remaining,missing]
  all_goals cases (text true c).read xs <;> rfl

end RCompress.Gzip.Resume.Narrow

namespace RCompress.Gzip.Resume.Narrow
open Wire Skip

def suffix := route.seq pair

theorem suffix_eq (x : Info) (xs : Bytes) :
    suffix.read x xs = (Compact.remainingFields.read x xs).map (fun (y,r) => (project y,r)) := by
  rw [suffix,Relay.read_seq,route_eq,Compact.pair,Scanner.read_bind]
  cases (extra (x.flags.toNat.testBit 2) x.crc).read xs with
  | none => rfl
  | some p =>
    obtain ⟨s,r⟩ := p
    simp only [Option.map_some,Option.bind_some,project,pair_eq,Option.map_map,Function.comp_def]

def complete := (Compact.leader.seq suffix).seq (Relay.localize fun x : Tail => trailer x.2)

def scanner := complete.scanner ()

theorem same (xs : Bytes) : scanner.read xs = Compact.scanner.read xs := by
  change complete.read () xs = Compact.complete.read () xs
  rw [complete,Compact.complete,Relay.read_seq,Relay.read_seq,Relay.read_seq,Relay.read_seq]
  cases Compact.leader.read () xs with
  | none => rfl
  | some p =>
    obtain ⟨x,r⟩ := p
    simp only [Option.bind_some,suffix_eq]
    cases Compact.remainingFields.read x r with
    | none => rfl
    | some q =>
      obtain ⟨y,t⟩ := q
      simp only [Option.map_some,Option.bind_some,Relay.local_read]
      rfl

theorem equivalent (xs : Bytes) :
    scanner.read xs = (readHeader xs).map (fun v => ((),v.2)) := by
  rw [same,Compact.equivalent,Skip.same]

theorem exact {xs rest : Bytes} :
    scanner.read xs = some ((),rest) ↔ ∃ h : Header, h.Valid ∧ xs = h.bytes++rest := by
  rw [same,Compact.exact]

def labels : Numbering Tail := (Numbering.numbers 3 (by decide)).pair stampCode

def numbered :=
  let a := (Scanner.numbered 3).choice ((Numbering.numbers 6 (by decide)).pair infoCode)
  let extras := (labels.pair Skip.short).choice (remainingCount.pair labels)
  let data := extras.choice (labels.choice labels)
  (a.choice data).choice (labels.pair Skip.short)

def start := Scanner.freeze numbered scanner.start
def feed := scanner.packed numbered

theorem decode (xs : Bytes) :
    Scanner.finish (feed start xs) = (readHeader xs).map fun v => ((),v.2) := by
  rw [← equivalent,feed,start,Scanner.packed_eq,Scanner.read,Scanner.fromState]
  cases scanner.feed scanner.start xs with
  | mk q r => cases q <;> rfl

theorem addition (s : Gate Nat Unit) (xs ys : Bytes) :
    feed s (xs++ys) =
      let (q,r) := feed s xs
      feed q (r++ys) := Scanner.packed_add ..

end RCompress.Gzip.Resume.Narrow

namespace RCompress.Gzip.Resume.Narrow
open Wire

theorem count : numbered.count = 857657741413642 := by decide +kernel

theorem width : 2^49 < numbered.count ∧ numbered.count ≤ 2^50 := by rw [count];decide

def freeze (x : Bytes) : BitVec 50 :=
  match (feed start x).1 with
  | .need n => BitVec.ofNat 50 n
  | _ => 0

def continueAt (w : BitVec 50) (xs : Bytes) := Scanner.finish (feed (.need w.toNat) xs)

variable {x y xs : Bytes}

theorem waiting (live : Live x) :
    ∃ n, feed start x = (.need n,[]) ∧ n < numbered.count := by
  obtain ⟨absent,tail,whole⟩ := live
  obtain ⟨h,header⟩ := whole
  have final := equivalent (x++tail)
  rw [header,Option.map_some,Scanner.read,Scanner.continuation] at final
  have now := equivalent x
  rw [absent,Option.map_none,Scanner.read,Scanner.fromState] at now
  rw [feed,start,Scanner.packed_eq]
  cases step : scanner.feed scanner.start x with
  | mk state r =>
    rw [step] at now final
    cases state with
    | need s => exact ⟨_,by rw [Scanner.exhausted step];rfl,numbered.bound s⟩
    | accept => contradiction
    | reject =>
      dsimp only at final
      rw [Scanner.reject_eq] at final
      contradiction

theorem exact_state (live : Live x) : feed start x = (.need (freeze x).toNat,[]) := by
  obtain ⟨_,step,bound⟩ := waiting live
  rw [freeze,step]
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le bound width.2)]

theorem resume (live : Live x) (tail : Bytes) :
    continueAt (freeze x) tail = (readHeader (x++tail)).map (fun v => ((),v.2)) := by
  rw [← decode,addition,exact_state live]
  rfl

theorem whole_iff (live : Live x) :
    Whole (x++xs) ↔ continueAt (freeze x) xs = some ((),[]) := by
  rw [resume live,Option.map_eq_some_iff,Whole]
  simp

theorem sufficient : Sufficient freeze := by
  intro a b left right eq tail
  rw [whole_iff left,whole_iff right,eq]

theorem tight : Sufficient freeze ∧
    ∀ n (save : Bytes → BitVec n), Sufficient save → 50 ≤ n :=
  ⟨sufficient,fun _ => minimum⟩

end RCompress.Gzip.Resume.Narrow

namespace RCompress.Wire.Scanner

/-- Reserve two ordinals for header complete and rejected. -/
structure StatusWord (σ : Type) (n : Nat) where
  numbering : Numbering σ
  room : numbering.count+2 ≤ 2^n

namespace StatusWord
variable {σ : Type} {n : Nat}

def pack (m : StatusWord σ n) : Gate σ Unit → BitVec n
  | .need s => BitVec.ofNat n (m.numbering.rank s)
  | .accept _ => BitVec.ofNat n m.numbering.count
  | .reject => BitVec.ofNat n (m.numbering.count+1)

def expand (m : StatusWord σ n) (w : BitVec n) : Gate σ Unit :=
  if w.toNat < m.numbering.count then .need (m.numbering.unrank w.toNat)
  else if w.toNat = m.numbering.count then .accept ()
  else .reject

theorem inverse (m : StatusWord σ n) (x : Gate σ Unit) : m.expand (m.pack x) = x := by
  have size := m.room
  cases x with
  | need s =>
    have limit := m.numbering.bound s
    rw [pack,expand,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),ite_eq_left limit,m.numbering.decode]
  | accept =>
    rw [pack,expand,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),ite_eq_right
      (Nat.lt_irrefl _),ite_eq_left rfl]
  | reject =>
    rw [pack,expand,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega)]

def consume (m : StatusWord σ n) (p : Scanner σ Unit) (w : BitVec n) (xs : Bytes) :=
  let (s,tail) := p.feed (m.expand w) xs
  (m.pack s,tail)

def finish (m : StatusWord σ n) (x : BitVec n × Bytes) :=
  Scanner.finish (m.expand x.1,x.2)

theorem whole (m : StatusWord σ n) (p : Scanner σ Unit) (xs : Bytes) :
    m.finish (m.consume p (m.pack p.start) xs) = p.read xs := by
  simp only [finish,consume,inverse,read,fromState]

theorem split (m : StatusWord σ n) (p : Scanner σ Unit) (w : BitVec n) (xs ys : Bytes) :
    m.consume p w (xs++ys) =
      let (state,tail) := m.consume p w xs
      m.consume p state (tail++ys) := by
  rw [consume,Scanner.resume]
  simp only [consume,inverse]

theorem invalid (m : StatusWord σ n) (p : Scanner σ Unit) {w : BitVec n}
    (bad : m.numbering.count < w.toNat) (xs : Bytes) :
    m.consume p w xs = (m.pack .reject,xs) := by
  rw [consume,expand,ite_eq_right (by omega),ite_eq_right (by omega),Scanner.rejected]

end StatusWord
end RCompress.Wire.Scanner

namespace RCompress.Gzip.Resume.Narrow

open Wire

abbrev State :=
  ((Scanner.Shelf 4 ⊕ Fin 6 × Skip.Info) ⊕
    (Tail × Scanner.Shelf 2 ⊕ Fin 65535 × Tail) ⊕ Tail ⊕ Tail) ⊕ Tail × Scanner.Shelf 2

def code : Scanner.StatusWord State 50 :=
  ⟨numbered,by rw [count];decide⟩

def empty := code.pack scanner.start
def step := code.consume scanner

theorem law (w : BitVec 50) (xs ys : Bytes) :
    step w (xs++ys) =
      let (state,tail) := step w xs
      step state (tail++ys) :=
  code.split scanner w xs ys

theorem parse (xs : Bytes) :
    code.finish (step empty xs) = (readHeader xs).map (fun v => ((),v.2)) :=
  (code.whole scanner xs).trans (equivalent xs)

theorem invalid {w : BitVec 50} (large : numbered.count < w.toNat) (xs : Bytes) :
    step w xs = (code.pack .reject,xs) :=
  code.invalid scanner large xs

theorem checkpoint {xs : Bytes} (live : Live xs) :
    step empty xs = (freeze xs,[]) := by
  have waiting := exact_state live
  rw [feed,start,Scanner.packed_eq] at waiting
  rw [step,empty,Scanner.StatusWord.consume,Scanner.StatusWord.inverse]
  cases seen : scanner.feed scanner.start xs with
  | mk status suffix =>
    rw [seen] at waiting
    cases status with
    | accept | reject => simp [Scanner.freeze] at waiting
    | need state =>
      simp only [Scanner.freeze,Prod.mk.injEq,Gate.need.injEq] at waiting
      change (BitVec.ofNat 50 (numbered.rank state),suffix) = _
      rw [waiting.1,waiting.2];simp

theorem saved (xs ys : Bytes) (live : Live xs) :
    code.finish (step (freeze xs) ys) = (readHeader (xs++ys)).map fun v => ((),v.2) := by
  rw [← parse,law,checkpoint live]
  rfl

theorem possible {xs : Bytes} {ys : Bytes} (live : Live xs) :
    Whole (xs++ys) ↔ code.finish (step (freeze xs) ys) = some ((),[]) := by
  rw [saved xs ys live,Option.map_eq_some_iff,Whole]
  simp

end RCompress.Gzip.Resume.Narrow
