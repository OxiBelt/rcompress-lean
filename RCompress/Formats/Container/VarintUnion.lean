import RCompress.Formats.Container.VarintTerminal

namespace RCompress.Wire.Varint.Stream.Terminal

/-- External validation checks the highest position, including the origin.
    Trusted outputs of the field scanner can omit this test. -/
def admissible (q : Cell) : Bool :=
  decide (128 ≤ q.toNat) && q.toNat.log2 % 7 == 0

theorem admitted {n : Nat} {a : Bytes} (h : field.accepts n a) :
    admissible (encode a.length n) := by
  have ⟨pos,lt⟩ := h.1.bounds
  have le := Nat.pow_le_pow_right (by decide : 0 < 128) pos
  rw [admissible,leading h.2 lt,number _ _ h.2 lt]
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq];omega

theorem valid (q : Cell) : admissible q ↔
    field.accepts (read q).1 (read q).2 ∧ encode (read q).2.length (read q).1 = q := by
  constructor
  · simp only [admissible,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    rintro ⟨pos,mod⟩
    have nz : q.toNat ≠ 0 := by omega
    let k := width q
    have log : q.toNat.log2 = 7*k := by unfold k width;omega
    have small := (Nat.log2_lt nz).mpr q.isLt
    have cap : k ≤ 9 := by omega
    have band := (Nat.log2_eq_iff nz).mp log
    rw [Nat.pow_succ',Nat.pow_mul,show 2^7 = 128 by decide] at band
    have big : 0 < k := by
      by_cases z : k = 0
      · rw [z,Nat.pow_zero] at band;omega
      · omega
    let v := q.toNat-128^k
    have lt : v < 128^k := by unfold v;omega
    have eq : encode k v = q := by
      apply BitVec.eq_of_toNat_eq
      rw [number _ _ cap lt]
      unfold v;omega
    have bytes : field.accepts v (expand k v) :=
      ⟨spelling big lt,by rw [extent];exact cap⟩
    have echo := recover bytes
    rw [extent,eq] at echo
    rw [echo]
    exact ⟨bytes,by rw [extent];exact eq⟩
  · rintro ⟨ok,h⟩
    have good := admitted ok
    rwa [h] at good

end RCompress.Wire.Varint.Stream.Terminal

namespace RCompress.Wire.Varint.Stream.Relay
open Terminal (Cell)

abbrev Status := Gate Bytes Result

def Legal : Status → Prop
  | .reject => True
  | .accept (n,bs) => field.accepts n bs
  | .need a => Pending a

def bias (u : Word.Reg) : Cell := BitVec.ofNat 64 (2^57+u.toNat)
def slot (q : Cell) : Bool := decide (q.toNat / 2^57 = 1)
def inner (q : Cell) : Word.Reg := BitVec.ofNat 57 q.toNat

def pack : Status → Cell
  | .reject => 0
  | .accept (n,bs) => Terminal.encode bs.length n
  | .need a => bias (Word.save a)

def openWord (q : Cell) : Option Status :=
  if q = 0 then some .reject
  else if slot q then
    let r := inner q
    if Word.admissible r then some (.need (Word.spelling r.toNat)) else none
  else if Terminal.admissible q then some (.accept (Terminal.read q)) else none

theorem biased (u : Word.Reg) : (bias u).toNat = 2^57+u.toNat := by
  have := u.isLt
  rw [bias,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem hot (u : Word.Reg) : bias u ≠ 0 ∧ slot (bias u) ∧ inner (bias u) = u := by
  have := u.isLt
  refine ⟨?_,?_,BitVec.eq_of_toNat_eq ?_⟩
  · intro h
    have e := biased u
    rw [h] at e;simp at e;omega
  · rw [slot,decide_eq_true_eq,biased];omega
  · rw [inner,BitVec.toNat_ofNat,biased,Nat.add_mod_left,Nat.mod_eq_of_lt this]

theorem cold {q : Cell} (ok : Terminal.admissible q) : q ≠ 0 ∧ slot q = false := by
  simp only [Terminal.admissible,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  refine ⟨by intro eq;rw [eq] at ok;simp at ok,?_⟩
  rw [slot,decide_eq_false_iff_not]
  intro eq
  have h : q.toNat.log2 = 57 := (Nat.log2_eq_iff (by omega)).mpr (by omega)
  omega

end RCompress.Wire.Varint.Stream.Relay

namespace RCompress.Wire.Varint.Stream.Relay
open Terminal (Cell)

variable {s : Status}

theorem roundtrip (ok : Legal s) : openWord (pack s) = some s := by
  cases s with
  | reject => rfl
  | need a =>
    have good : Word.admissible (Word.save a) := (Word.admissible_iff _).mpr ⟨a,ok,rfl⟩
    have ⟨nz,h,pos⟩ := hot (Word.save a)
    have hi : High a := (show Pending a from ok).1
    rw [pack,openWord,ite_eq_right nz,ite_eq_left h,pos,ite_eq_left good,
      Word.saved ok,Word.spell hi]
  | accept t =>
    obtain ⟨n,bs⟩ := t
    change field.accepts n bs at ok
    have valid := Terminal.admitted ok
    obtain ⟨nz,no⟩ := cold valid
    rw [pack,openWord,ite_eq_right nz,no,ite_eq_right (by decide),
      ite_eq_left valid,Terminal.recover ok]

theorem closed (q : Cell) (s : Status) :
    openWord q = some s ↔ Legal s ∧ pack s = q := by
  constructor
  · intro ok
    rw [openWord] at ok
    split at ok
    next zero => cases ok;exact ⟨trivial,zero.symm⟩
    next =>
      split at ok
      next here =>
        dsimp only at ok
        split at ok
        next good =>
          cases ok
          have ⟨hi,eq⟩ := Word.unpack good
          refine ⟨hi,?_⟩
          rw [pack,eq]
          apply BitVec.eq_of_toNat_eq
          rw [biased,inner,BitVec.toNat_ofNat]
          rw [slot,decide_eq_true_eq] at here
          omega
        next => contradiction
      next =>
        split at ok
        next good =>
          cases ok
          have ⟨valid,eq⟩ := (Terminal.valid q).mp good
          generalize Terminal.read q = a at *
          cases a
          exact ⟨valid,eq⟩
        next => contradiction
  · rintro ⟨h,rfl⟩
    exact roundtrip h

end RCompress.Wire.Varint.Stream.Relay

namespace RCompress.Wire.Varint.Stream.Relay

abbrev Domain := Option (State ⊕ Terminal.Complete)

def inventory := (numbers.choice Terminal.completion).optional

def gate : Domain → Status
  | none => .reject
  | some (.inl a) => .need a.val
  | some (.inr x) => .accept (Terminal.output x)

theorem law (x : Domain) : Legal (gate x) := by
  rcases x with _ | (a|x)
  · trivial
  · exact a.property
  · exact Terminal.legal x

theorem one (x y : Domain) (same : gate x = gate y) : x = y := by
  rcases x with _ | (a|x) <;> rcases y with _ | (b|y) <;> simp [gate] at same ⊢
  · exact Subtype.ext same
  · exact Terminal.unique x y (congrArg Prod.snd same)

theorem onto {s : Status} (h : Legal s) : ∃ x, gate x = s := by
  rcases s with a|⟨n,b⟩|_
  · exact ⟨some (.inl ⟨a,h⟩),rfl⟩
  · obtain ⟨x,ok⟩ := Terminal.represent (show field.accepts n b from h)
    exact ⟨some (.inr x),congrArg Gate.accept ok⟩
  · exact ⟨none,rfl⟩

theorem size : inventory.count = 9368621990191071490 := by decide +kernel

end RCompress.Wire.Varint.Stream.Relay

namespace RCompress.Wire.Varint.Stream.Relay

def index : Status → Domain
  | .reject => none
  | .need a => some (.inl (Stream.recover (rank a)))
  | .accept (_,bs) => some (.inr (Stream.recover (rank bs.dropLast),
      ⟨(bs.getLastD 0).toNat%128,Nat.mod_lt _ (by decide)⟩))

theorem fromGate (x : Domain) : index (gate x) = x := by
  rcases x with _|(a|⟨a,d⟩)
  · rfl
  · exact congrArg (fun v => some (Sum.inl v : State ⊕ Terminal.Complete)) (numbers.decode a)
  · have prior : Stream.recover (rank a.val) = a := numbers.decode _
    have lt := d.isLt
    simp [index,gate,Terminal.output,prior,UInt8.toNat_ofNat',Nat.mod_eq_of_lt lt,
      Nat.mod_eq_of_lt (show d.val < 256 by omega)]

theorem openIndex {s : Status} (h : Legal s) : gate (index s) = s := by
  obtain ⟨x,rfl⟩ := onto h
  rw [fromGate]

def Possible (α : Type) :=
  ∃ (save : Status → α) (resume : α → Option Status),
    ∀ s, Legal s → resume (save s) = some s

theorem exact {α : Type} (q : Numbering α) : Possible α ↔ inventory.count ≤ q.count := by
  constructor
  · rintro ⟨f,g,eq⟩
    refine inventory.minimum (fun x => q.rank (f (gate x))) ?_ _ (fun _ => q.bound _)
    intro x y same
    have h := congrArg q.unrank same
    rw [q.decode,q.decode] at h
    exact one _ _ (Option.some.inj (by rw [← eq _ (law x),← eq _ (law y),h]))
  · intro cap
    refine ⟨fun s => q.unrank (inventory.rank (index s)),
      fun z => some (gate (inventory.unrank (q.rank z))),?_⟩
    intro s ok
    dsimp only
    rw [q.encode _ (Nat.lt_of_lt_of_le (inventory.bound _) cap),inventory.decode]
    exact congrArg some (openIndex ok)

theorem width (n : Nat) : Possible (BitVec n) ↔ 64 ≤ n := by
  rw [exact (Numbering.word n),size]
  change 9368621990191071490 ≤ 2^n ↔ _
  constructor
  · intro fit
    by_cases small : n ≤ 63
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) small;omega
    · omega
  · intro fit
    have := Nat.pow_le_pow_right (by decide : 0 < 2) fit;omega

end RCompress.Wire.Varint.Stream.Relay
