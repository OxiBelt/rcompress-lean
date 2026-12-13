import RCompress.Core.Relay
import RCompress.Formats.Gzip.SkipHeader

namespace RCompress.Gzip.Skip.Compact
open Wire

def bump (x : Info) (b : UInt8) := {x with crc := tick x.crc b}

theorem bump_eq (x : Info) (xs : Bytes) :
    xs.foldl bump x = {x with crc := fold x.crc xs} := by
  induction xs generalizing x with
  | nil => rfl
  | cons b bs ih => exact ih (bump x b)

def withLength (x : Info) := Scanner.fixed 2 (fun bs => (count bs).map (x,·))

theorem withLength_eq (x : Info) (xs : Bytes) :
    (withLength x).read xs = (xlen.read xs).map fun (n,r) => ((x,n),r) := by
  rw [withLength,xlen,Scanner.read_fixed,Scanner.read_fixed]
  split
  · cases count (xs.take 2) <;> rfl
  · rfl

def fromLength : Relay (Fin 65535 × Info) (Info × Fin 65536) Info where
  enter v := Scanner.pending v.2.val {v.1 with crc := fold v.1.crc (little 2 v.2.val)}
    (Nat.le_of_lt_succ v.2.isLt)
  next t b := Scanner.pending t.1.val (bump t.2 b) (Nat.le_of_lt t.1.isLt)

def extraPart := (Relay.localize withLength).seq fromLength

def extraField := Relay.optional (fun x => x.flags.toNat.testBit 2) extraPart

theorem extraPart_eq (x : Info) (xs : Bytes) :
    extraPart.read x xs = ((extra true x.crc).read xs).map fun (c,r) => ({x with crc := c},r) := by
  rw [extraPart,Relay.read_seq,Relay.local_read,withLength_eq,extra,Scanner.read_optional,
    ite_eq_left rfl,Scanner.read_bind]
  cases xlen.read xs with
  | none => rfl
  | some value =>
    obtain ⟨n,r⟩ := value
    change (Scanner.counted bump n.val {x with crc := fold x.crc (little 2 n.val)}
      (Nat.le_of_lt_succ n.isLt)).read r =
      ((Scanner.counted tick n.val (fold x.crc (little 2 n.val)) (Nat.le_of_lt_succ n.isLt)).read r).map _
    have combined {α} (f : α → UInt8 → α) (init : α) :
        (Scanner.counted f n.val init (Nat.le_of_lt_succ n.isLt)).read r =
        if n.val ≤ r.length then some ((r.take n.val).foldl f init,r.drop n.val) else none :=
      Scanner.count_from f n.val init (Nat.le_of_lt_succ n.isLt) n.val init (Nat.le_of_lt_succ n.isLt) r
    rw [combined,combined]
    split
    · rw [bump_eq];rfl
    · rfl

theorem extra_eq (x : Info) (xs : Bytes) :
    extraField.read x xs =
      ((extra (x.flags.toNat.testBit 2) x.crc).read xs).map fun (c,r) => ({x with crc := c},r) := by
  rw [extraField,Relay.optional_read]
  cases x.flags.toNat.testBit 2 with
  | true => exact extraPart_eq ..
  | false => simp [extra,Scanner.read_optional]

def string : Relay Info Info Info where
  enter x := .need x
  next x b := if b = 0 then .accept (bump x b) else .need (bump x b)

def stringField (i : Nat) := Relay.optional (fun x => x.flags.toNat.testBit i) string

theorem string_eq (x : Info) (xs : Bytes) :
    string.read x xs = ((text true x.crc).read xs).map fun (c,r) => ({x with crc := c},r) := by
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

theorem field_eq (i : Nat) (x : Info) (xs : Bytes) :
    (stringField i).read x xs =
      ((text (x.flags.toNat.testBit i) x.crc).read xs).map fun (c,r) => ({x with crc := c},r) := by
  rw [stringField,Relay.optional_read]
  cases x.flags.toNat.testBit i with
  | true => exact string_eq ..
  | false => simp [text,Scanner.read_optional]

end RCompress.Gzip.Skip.Compact
