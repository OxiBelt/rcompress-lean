import RCompress.Core.FoldScan
import RCompress.Formats.Gzip.Header

namespace RCompress.Gzip.Skip
open Wire

abbrev Stamp := Option CRC.Word

def tick (s : Stamp) (x : UInt8) := s.map (fun word => CRC.update word x)
def fold (s : Stamp) (xs : Bytes) := xs.foldl tick s
def seed (b : Base) : Stamp := if b.flag 1 then some CRC.init else none

theorem append (s : Stamp) (xs ys : Bytes) : fold s (xs++ys) = fold (fold s xs) ys :=
  List.foldl_append

theorem compute (s : Stamp) (xs : Bytes) :
    fold s xs = s.map (fun word => CRC.run word xs) := by
  induction xs generalizing s with
  | nil => cases s <;> rfl
  | cons b xs ih =>
    change fold (tick s b) xs = _
    rw [ih,tick,CRC.update_eq]
    cases s <;> rfl

structure Info where
  flags : UInt8
  crc : Stamp

def init (b : Base) := Info.mk b.flags (fold (seed b) b.bytes)

def inspect (xs : Bytes) := (readBase xs).map (fun z => init z.1)

def base := Scanner.fixed 10 inspect

variable {s y : Stamp} {flag : Bool} {xs rest : Bytes} {info : Info}

theorem base_ok :
    base.read xs = some (info,rest) ↔
    ∃ b : Base, b.Valid ∧ xs = b.bytes++rest ∧ info = init b := by
  rw [base,Scanner.fixed_iff]
  constructor
  · rintro ⟨pre,size,got,rfl⟩
    obtain ⟨⟨b,tail⟩,hit,eq⟩ := Option.map_eq_some_iff.mp got
    obtain ⟨ok,rfl⟩ := base_iff.mp hit
    have len : b.bytes.length = 10 := by simp [Base.bytes]
    rw [List.length_append,len] at size
    have empty : tail = [] := List.eq_nil_iff_length_eq_zero.mpr (by omega)
    subst tail
    exact ⟨b,ok,by simp,eq.symm⟩
  · rintro ⟨b,ok,rfl,rfl⟩
    have read : readBase b.bytes = some (b,[]) := base_iff.mpr ⟨ok,by simp⟩
    exact ⟨b.bytes,by simp [Base.bytes],by simp [inspect,read],rfl⟩

def count (xs : Bytes) : Option (Fin 65536) := do
  let (n,_) ← readLittle 2 xs
  if lt : n < 65536 then some ⟨n,lt⟩ else none

def xlen := Scanner.fixed 2 count

theorem xlen_ok {n : Fin 65536} :
    xlen.read xs = some (n,rest) ↔ xs = little 2 n.val ++ rest := by
  rw [xlen,Scanner.fixed_iff]
  constructor
  · rintro ⟨pre,len,got,rfl⟩
    obtain ⟨⟨m,tail⟩,hit,ok⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨_,rfl⟩ := readLittle_iff.mp hit
    dsimp only at ok
    split at ok
    next =>
      cases ok
      have empty : tail = [] := by simp at len;exact len
      simp [empty]
    next => contradiction
  · rintro rfl
    have fits : n.val < 2^(8*2) := n.isLt
    have read : readLittle 2 (little 2 n.val) = some (n.val,[]) := readLittle_iff.mpr ⟨fits,by simp⟩
    exact ⟨_,by simp,by simp [count,read,n.isLt],rfl⟩

def extra (flag : Bool) (s : Stamp) :=
  Scanner.optional flag (xlen.bind fun n =>
    Scanner.counted tick n.val (fold s (little 2 n.val)) (Nat.le_of_lt_succ n.isLt)) s

theorem extra_ok :
    (extra flag s).read xs = some (y,rest) ↔
      ∃ v, Extra flag v ∧ xs = extraBytes flag v++rest ∧ y = fold s (extraBytes flag v) := by
  cases flag with
  | false => simp [extra,Scanner.read_optional,Extra,extraBytes,fold,eq_comm,and_comm]
  | true =>
    rw [extra,Scanner.read_optional,ite_eq_left rfl,Scanner.bind_iff]
    constructor
    · rintro ⟨n,tail,head,more⟩
      obtain ⟨v,len,rfl,rfl⟩ := Scanner.count_iff.mp more
      rw [xlen_ok] at head
      exact ⟨v,by rw [Extra,len];exact n.isLt,by simp [extraBytes,len,head],
        by rw [extraBytes,ite_eq_left rfl,append,len];rfl⟩
    · rintro ⟨v,lt,rfl,rfl⟩
      have pos : v.length < 65536 := lt
      refine ⟨⟨v.length,pos⟩,v++rest,xlen_ok.mpr (by simp [extraBytes]),?_⟩
      exact Scanner.count_iff.mpr ⟨v,rfl,append ..,rfl⟩

def text (flag : Bool) (s : Stamp) := Scanner.optional flag (Scanner.throughZero tick s) s

theorem text_ok :
    (text flag s).read xs = some (y,rest) ↔
      ∃ v, Text flag v ∧ xs = textBytes flag v++rest ∧ y = fold s (textBytes flag v) := by
  cases flag with
  | false => simp [text,Scanner.read_optional,Text,textBytes,fold,eq_comm,and_comm]
  | true =>
    rw [text,Scanner.read_optional,ite_eq_left rfl,Scanner.read]
    change (Scanner.throughZero tick s).fromState (.need s) xs = some (y,rest) ↔ _
    rw [Scanner.zero_from]
    simp [Text,textBytes,fold,and_comm,and_left_comm]

end RCompress.Gzip.Skip
