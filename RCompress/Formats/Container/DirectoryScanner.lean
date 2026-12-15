import RCompress.Formats.Container.DirectoryKeys
import RCompress.Formats.Container.ChunkFeed
import RCompress.Algorithms.ExactPadding

namespace RCompress.Container.Stream.Match
open Wire

def number : Scanner Reg Nat :=
  Varint.Stream.Word.scanner.filterMap (fun r => some r.1)

theorem numeric {xs tail : Bytes} {n : Nat} :
    number.read xs = some (n,tail) ↔
      ∃ field, Varint.field.accepts n field ∧ xs = field++tail := by
  rw [number,Scanner.filter_iff]
  constructor
  · rintro ⟨⟨i,bs⟩,hit,h⟩
    cases h
    exact ⟨_,Varint.Stream.Word.read_iff.mp hit⟩
  · rintro ⟨bs,hit⟩
    exact ⟨(n,bs),Varint.Stream.Word.read_iff.mpr hit,rfl⟩

inductive Buffer where
  | compare (first : UInt8) (tail : Bytes)
  | copy (left : Nat) (rev : Bytes)
  deriving DecidableEq, Repr, BEq

def expect (endAt : Carry) : Bytes → Gate Buffer Carry
  | [] => .accept endAt
  | x::xs => .need (.compare x xs)

def verify (target : Bytes) (endAt : Carry) : Scanner Buffer Carry where
  start := expect endAt target
  next state b := match state with
    | .compare x xs => if b = x then expect endAt xs else .reject
    | .copy .. => .reject

theorem compare_eq (target : Bytes) (endAt : Carry) (todo xs tail : Bytes) (out : Carry) :
    (verify target endAt).fromState (expect endAt todo) xs = some (out,tail) ↔
      out = endAt ∧ xs = todo++tail := by
  induction todo generalizing xs with
  | nil => simp [expect,Scanner.accept_eq,eq_comm]
  | cons x todo ih =>
    cases xs with
    | nil => simp [expect,Scanner.fromState,Scanner.feed,Scanner.finish]
    | cons b xs =>
      rw [expect,Scanner.need_eq]
      change (verify target endAt).fromState
        (if b = x then expect endAt todo else .reject) xs = _ ↔ _
      by_cases eq : b = x
      · subst b;simp [ih]
      · simp [eq,Scanner.reject_eq]

theorem verified {target xs tail : Bytes} {endAt out : Carry} :
    (verify target endAt).read xs = some (out,tail) ↔
      out = endAt ∧ xs = target++tail := compare_eq target endAt target xs tail out

end RCompress.Container.Stream.Match

namespace RCompress.Container.Stream.Match
open Wire

def save (p : Nat) (future : List Entry) (rev : Bytes) : Nat → Gate Buffer Carry
  | 0 => .accept (.future (⟨p,rev.reverse⟩::future))
  | k+1 => .need (.copy k rev)

def record (p n : Nat) (future : List Entry) : Scanner Buffer Carry where
  start := save p future [] n
  next state b := match state with
    | .compare .. => .reject
    | .copy k rev => save p future (b::rev) k

theorem record_eq (p n : Nat) (future : List Entry) (rev : Bytes) (k : Nat)
    (xs tail : Bytes) (out : Carry) :
    (record p n future).fromState (save p future rev k) xs = some (out,tail) ↔
      ∃ data : Bytes, data.length = k ∧ xs = data++tail ∧
        out = .future (⟨p,rev.reverse++data⟩::future) := by
  induction k generalizing xs rev with
  | zero =>
    rw [save,Scanner.accept_eq]
    simp [eq_comm,and_comm]
  | succ k ih =>
    cases xs with
    | nil =>
      simp [save,Scanner.fromState,Scanner.feed,Scanner.finish]
      intro x h empty;subst x;contradiction
    | cons b xs =>
      rw [save,Scanner.need_eq]
      change (record p n future).fromState (save p future (b::rev) k) xs = _ ↔ _
      rw [ih]
      constructor
      · rintro ⟨bs,h,rfl,rfl⟩
        exact ⟨b::bs,by simp [h],rfl,by simp⟩
      · rintro ⟨_|⟨a,bs⟩,h,e,rfl⟩
        · contradiction
        obtain ⟨rfl,rfl⟩ := List.cons.inj e
        exact ⟨bs,Nat.succ.inj h,rfl,by simp⟩

theorem captured {p n : Nat} {future : List Entry} {xs tail : Bytes} {out : Carry} :
    (record p n future).read xs = some (out,tail) ↔
      ∃ data : Bytes, data.length = n ∧ xs = data++tail ∧ out = .future (⟨p,data⟩::future) :=
  record_eq p n future [] n xs tail out

def content (q : Carry) (p n : Nat) : Scanner Buffer Carry :=
  match q with
  | .pending e es =>
    if e.head.length = n then verify e.head (start es) else Scanner.stop none
  | .future rev => record p n rev

def compatible (q : Carry) (p : Nat) :=
  match q with
  | .pending e _ => e.ptr = p
  | .future _ => True

instance (q : Carry) (p : Nat) : Decidable (compatible q p) := by
  unfold compatible
  split <;> infer_instance

def payload (q : Carry) (p : Nat) :=
  if compatible q p then number.bind (content q p) else Scanner.stop none

def row (q : Carry) := number.bind (payload q)

end RCompress.Container.Stream.Match

namespace RCompress.Container.Stream.Match
open Wire ByteGrammar

variable {q out : Carry} {n p : Nat} {xs tail : Bytes}

theorem content_iff (ok : compatible q p) :
    (content q p n).read xs = some (out,tail) ↔
      ∃ data : Bytes, data.length = n ∧ xs = data++tail ∧ push q ⟨p,data⟩ = some out := by
  cases q with
  | future rev => rw [content,captured];simp [push,eq_comm]
  | pending e es =>
    obtain ⟨k,head⟩ := e
    change k = p at ok
    subst k
    constructor
    · intro hit
      rw [content] at hit
      split at hit
      next le =>
        obtain ⟨rfl,same⟩ := verified.mp hit
        exact ⟨head,le,same,by simp [push]⟩
      next => simp [Scanner.read_stop] at hit
    · rintro ⟨data,len,rfl,hit⟩
      rw [push] at hit
      split at hit
      next eq =>
        cases eq;cases hit
        rw [content,ite_eq_left len]
        exact verified.mpr ⟨rfl,rfl⟩
      next => contradiction

theorem agrees {e : Entry} (hit : push q e = some out) : compatible q e.ptr := by
  cases q with
  | future => trivial
  | pending x es =>
    rw [push] at hit
    split at hit
    next same => cases same;rfl
    next => contradiction

theorem payload_iff :
    (payload q p).read xs = some (out,tail) ↔
      ∃ data field, Varint.field.accepts (List.length data) field ∧
        xs = field++data++tail ∧ push q ⟨p,data⟩ = some out := by
  constructor
  · intro hit
    rw [payload] at hit
    split at hit
    next ok =>
      obtain ⟨m,ys,first,last⟩ := Scanner.bind_iff.mp hit
      obtain ⟨raw,law,rfl⟩ := numeric.mp first
      obtain ⟨data,rfl,rfl,good⟩ := (content_iff ok).mp last
      exact ⟨_,_,law,(List.append_assoc ..).symm,good⟩
    next => simp [Scanner.read_stop] at hit
  · rintro ⟨data,field,ok,rfl,good⟩
    have eq : compatible q p := agrees good
    rw [payload,ite_eq_left eq,List.append_assoc]
    exact Scanner.bind_iff.mpr ⟨data.length,_,numeric.mpr ⟨_,ok,rfl⟩,
      (content_iff eq).mpr ⟨_,rfl,rfl,good⟩⟩

end RCompress.Container.Stream.Match

namespace RCompress.Container.Stream.Match
open Wire ByteGrammar

variable {q out : Carry} {e : Entry} {xs tail : Bytes}

theorem entry_iff :
    Entry.parser.accepts e xs ↔
      ∃ a b, Varint.field.accepts e.ptr a ∧ Varint.field.accepts e.head.length b ∧
        xs = a++(b++e.head) := by
  constructor
  · rintro ⟨ptr,a,bs,head,got,rfl⟩
    obtain ⟨data,valid,rfl⟩ := bind_pure.mp got
    obtain ⟨b,field,rfl⟩ := blob_iff.mp valid
    exact ⟨_,_,head,field,rfl⟩
  · rintro ⟨a,b,ptr,len,rfl⟩
    exact compose ptr (bind_pure.mpr ⟨e.head,blob_iff.mpr ⟨_,len,rfl⟩,rfl⟩)

theorem row_iff :
    (row q).read xs = some (out,tail) ↔
      ∃ e raw, Entry.parser.accepts e raw ∧ xs = raw++tail ∧ push q e = some out := by
  rw [row,Scanner.bind_iff]
  constructor
  · rintro ⟨ptr,ys,head,got⟩
    obtain ⟨a,first,rfl⟩ := numeric.mp head
    obtain ⟨data,b,second,rfl,done⟩ := payload_iff.mp got
    exact ⟨⟨ptr,data⟩,a++(b++data),entry_iff.mpr ⟨_,_,first,second,rfl⟩,
      (List.append_assoc ..).symm,done⟩
  · rintro ⟨e,raw,h,rfl,done⟩
    obtain ⟨a,b,ptr,len,rfl⟩ := entry_iff.mp h
    exact ⟨e.ptr,(b++e.head)++tail,numeric.mpr ⟨_,ptr,List.append_assoc ..⟩,
      payload_iff.mpr ⟨e.head,_,len,rfl,done⟩⟩

theorem rejects_pointer {p : Nat} {raw : Bytes} {es : List Entry}
    (conflict : e.ptr ≠ p) (ok : Varint.field.accepts p raw) (tail : Bytes) :
    let r := row (.pending e es)
    r.feed r.start (raw++tail) = (.reject,tail) := by
  have got : number.read (raw++tail) = some (p,tail) := numeric.mpr ⟨_,ok,rfl⟩
  simp only [row,Scanner.bind_feed]
  rw [show number.feed number.start (raw++tail) = (.accept p,tail) from
    Scanner.accepted_iff.mp got]
  simp [Scanner.transfer,payload,compatible,conflict,Scanner.stop,Scanner.rejected,Scanner.right]

end RCompress.Container.Stream.Match

namespace RCompress.Container.Stream.Match
open Wire

theorem rejects_size {e : Entry} {es : List Entry} {a b : Bytes} {n : Nat}
    (first : Varint.field.accepts e.ptr a) (next : Varint.field.accepts n b)
    (diff : e.head.length ≠ n) (tail : Bytes) :
    let r := row (.pending e es)
    r.feed r.start (a++(b++tail)) = (.reject,tail) := by
  have ptr : number.feed number.start (a++(b++tail)) = (.accept e.ptr,b++tail) :=
    Scanner.accepted_iff.mp (numeric.mpr ⟨_,first,rfl⟩)
  have len : number.feed number.start (b++tail) = (.accept n,tail) :=
    Scanner.accepted_iff.mp (numeric.mpr ⟨_,next,rfl⟩)
  simp only [row,Scanner.bind_feed,ptr,Scanner.transfer,payload,compatible,↓reduceIte,
    len,content,diff,Scanner.stop,Scanner.rejected]
  rfl

theorem available {q r : Carry} {a tail : Bytes} (hit : (row q).read a = some (r,tail)) :
    2+tail.length ≤ a.length ∧ (row q).calls (row q).start a + tail.length = a.length := by
  have eq := (row q).cost (row q).start a
  rw [Scanner.accepted_iff.mp hit] at eq
  refine ⟨?_,eq⟩
  obtain ⟨_,_,yes,rfl,_⟩ := row_iff.mp hit
  rw [List.length_append]
  exact Nat.add_le_add_right (Entry.valid yes).2 _

end RCompress.Container.Stream.Match
