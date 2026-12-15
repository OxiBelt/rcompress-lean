import RCompress.Formats.Gzip.ExtraIndex
import RCompress.Formats.Gzip.HeaderPending

namespace RCompress.Gzip.Resume.Language

/-- Exactly m zero-terminated fields, with no trailing bytes. -/
def Words : Nat → Bytes → Prop
  | 0,xs => xs = []
  | m+1,xs => ∃ word rest, 0 ∉ word ∧ Words m rest ∧ xs = word ++ 0 :: rest

def number (name comment : Bool) := name.toNat + comment.toNat

variable {xs : Bytes}

theorem one :
    Words 1 xs ↔ ∃ word : Bytes, 0 ∉ word ∧ xs = word ++ [0] := by
  simp [Words]

theorem two :
    Words 2 xs ↔ ∃ a b : Bytes, 0 ∉ a ∧ 0 ∉ b ∧ xs = a ++ 0 :: (b ++ [0]) := by
  rw [show 2 = 1+1 by rfl,Words]
  constructor
  · rintro ⟨a,rest,h,ok,rfl⟩
    obtain ⟨b,g,rfl⟩ := one.mp ok
    exact ⟨_,_,h,g,rfl⟩
  · rintro ⟨a,b,h,g,rfl⟩
    exact ⟨_,_,h,one.mpr ⟨_,g,rfl⟩,rfl⟩

theorem combine (name comment : Bool) :
    Words (number name comment) xs ↔
      ∃ a b, Text name a ∧ Text comment b ∧
        xs = textBytes name a ++ textBytes comment b := by
  cases name <;> cases comment <;>
    simp [number,Bool.toNat,Text,textBytes,one,two,List.append_assoc]
  rfl

theorem next_word (m : Nat) (b : UInt8) (xs : Bytes) :
    Words (m+1) (b::xs) ↔ Words (if b = 0 then m else m+1) xs := by
  constructor
  · rintro ⟨_|⟨a,word⟩,rest,good,words,eq⟩
    · cases eq;simpa using words
    · rw [List.cons_append] at eq
      cases eq
      simp at good
      rw [ite_eq_right (Ne.symm good.1)]
      exact ⟨_,_,good.2,words,rfl⟩
  · split
    next zero => subst b;intro tail;exact ⟨[],_,by simp,tail,rfl⟩
    next ne =>
      rintro ⟨word,rest,h,ok,rfl⟩
      exact ⟨b::word,rest,by simp [h,Ne.symm ne],ok,rfl⟩

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language

abbrev Stamp := Option CRC.Word

inductive Phase where
  | strings (m : Nat)
  | low (m : Nat)
  | high (m : Nat) (low : UInt8)
  deriving DecidableEq, Repr, BEq

def Phase.m : Phase → Nat
  | .strings m | .low m | .high m _ => m

structure Body where
  skip : Nat
  stage : Phase
  crc : Stamp
  deriving DecidableEq, Repr, BEq

def advance (s : Stamp) (xs : Bytes) := s.map fun x => CRC.run x xs

def tag : Stamp → Bytes
  | none => []
  | some x => CRC.Header.field x

def cut (n : Nat) (tail : Bytes → Prop) (xs : Bytes) :=
  ∃ a b, a.length = n ∧ tail b ∧ xs = a ++ b

def size (lo hi : UInt8) := lo.toNat + 256*hi.toNat

def withLow (m : Nat) (lo : UInt8) (xs : Bytes) :=
  ∃ hi data, cut (size lo hi) (Words m) data ∧ xs = hi :: data

def Phase.Lang : Phase → Bytes → Prop
  | .strings m => Words m
  | .high m lo => withLow m lo
  | .low m => fun xs => ∃ lo ys, withLow m lo ys ∧ xs = lo :: ys

def Body.Raw (q : Body) := cut q.skip q.stage.Lang

def Body.Accept (q : Body) (xs : Bytes) :=
  ∃ data, q.Raw data ∧ xs = data ++ tag (advance q.crc data)

theorem moved (s : Stamp) (xs ys : Bytes) :
    advance s (xs ++ ys) = advance (advance s xs) ys := by
  cases s <;> simp [advance,CRC.append]

theorem untouched (s : Stamp) : advance s [] = s := by cases s <;> rfl

theorem atStart (t : Bytes → Prop) (xs : Bytes) : cut 0 t xs ↔ t xs := by
  simp [cut]

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language
open Wire

def entry (extra : Bool) (m : Nat) := if extra then Phase.low m else Phase.strings m

theorem sizing (lo hi : UInt8) :
    size lo hi < 65536 ∧ [lo,hi] = little 2 (size lo hi) :=
  leField_iff.mp (Subfields.half lo hi)

theorem with_extra (extra : Bool) (m : Nat) (xs : Bytes) :
    (entry extra m).Lang xs ↔
      ∃ data tail, Extra extra data ∧ Words m tail ∧ xs = extraBytes extra data ++ tail := by
  cases extra with
  | false => simp [entry,Phase.Lang,Extra,extraBytes]
  | true =>
    constructor
    · rintro ⟨lo,_,⟨hi,_,⟨data,tail,len,words,rfl⟩,rfl⟩,rfl⟩
      obtain ⟨small,eq⟩ := sizing lo hi
      refine ⟨data,tail,by simp [Extra,len,small],words,?_⟩
      simp [extraBytes,len,← eq]
    · rintro ⟨data,tail,ok,words,rfl⟩
      have length : data.length < 65536 := by simpa [Extra] using ok
      obtain ⟨lo,hi,eq,n⟩ := Subfields.components length
      refine ⟨lo,_,⟨hi,_,⟨data,tail,n,words,rfl⟩,rfl⟩,?_⟩
      simp [extraBytes,eq]

def stage (f : UInt8) := entry (f.toNat.testBit 2)
  (number (f.toNat.testBit 3) (f.toNat.testBit 4))

theorem rest (f : UInt8) (xs : Bytes) :
    (stage f).Lang xs ↔
      ∃ d a b, Extra (f.toNat.testBit 2) d ∧ Text (f.toNat.testBit 3) a ∧
        Text (f.toNat.testBit 4) b ∧ xs =
          extraBytes (f.toNat.testBit 2) d ++ textBytes (f.toNat.testBit 3) a ++
          textBytes (f.toNat.testBit 4) b := by
  rw [stage,with_extra]
  constructor
  · rintro ⟨d,tail,g,h,rfl⟩
    obtain ⟨a,b,p,q,rfl⟩ := combine _ _ |>.mp h
    exact ⟨_,_,_,g,p,q,(List.append_assoc ..).symm⟩
  · rintro ⟨d,a,b,g,h,k,rfl⟩
    exact ⟨d,_,g,(combine ..).mpr ⟨_,_,h,k,rfl⟩,List.append_assoc ..⟩

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language
open Wire

def opening (f : UInt8) : Bytes := [31,139,8,f]

def beginAt (f : UInt8) : Body :=
  ⟨6,stage f,if f.toNat.testBit 1 then some (CRC.run CRC.init (opening f)) else none⟩

theorem suffix6 (b : Base) :
    ∃ data : Bytes, data.length = 6 ∧ b.bytes = opening b.flags ++ data :=
  ⟨little 4 b.time ++ [b.extraFlags,b.os],by simp,by simp [Base.bytes,opening]⟩

theorem any6 {f : UInt8} (ok : f.toNat < 32) {xs : Bytes} (len : xs.length = 6) :
    ∃ b : Base, b.Valid ∧ b.flags = f ∧ b.bytes = opening f ++ xs := by
  have endLen : (xs.drop 4).length = 2 := by rw [List.length_drop,len]
  obtain ⟨a,b,last⟩ : ∃ a b, xs.drop 4 = [a,b] := by
    generalize xs.drop 4 = t at *
    rcases t with _|⟨u,_|⟨v,_|⟨_,_⟩⟩⟩ <;> simp_all
  have first : (xs.take 4).length = 4 := List.length_take_of_le (by omega)
  let n := value (unpack (xs.take 4))
  obtain ⟨fit,wire⟩ := leField_iff.mp (show LEField 4 n (xs.take 4) from ⟨first,rfl⟩)
  refine ⟨⟨f,n,a,b⟩,⟨ok,fit⟩,rfl,?_⟩
  change opening f ++ little 4 n ++ [a,b] = _
  rw [← wire,← last,List.append_assoc,List.take_append_drop]

theorem mark (f : UInt8) (data : Bytes) :
    tag (advance (beginAt f).crc data) =
      if f.toNat.testBit 1 then little 2 (CRC.digest4 (opening f ++ data) % 65536) else [] := by
  rw [beginAt,CRC.digest4_eq,CRC.digest,CRC.append]
  cases eq : f.toNat.testBit 1 <;> rfl

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language
open Wire

variable {f : UInt8} {xs : Bytes}

theorem raw_iff (ok : f.toNat < 32) :
    (beginAt f).Raw xs ↔ ∃ h : Header, h.Valid ∧ h.base.flags = f ∧ h.core = opening f ++ xs := by
  constructor
  · rintro ⟨a,tail,sz,fields,rfl⟩
    obtain ⟨b,base,flag,eq⟩ := any6 ok sz
    obtain ⟨d,u,v,extra,name,comment,rfl⟩ := (rest f tail).mp fields
    refine ⟨⟨b,d,u,v⟩,?_,flag,?_⟩
    · simp only [Header.Valid,Base.flag,flag]
      exact ⟨base,extra,name,comment⟩
    · simp [Header.core,Base.flag,eq,flag,List.append_assoc]
  · rintro ⟨h,valid,rfl,eq⟩
    obtain ⟨a,sz,head⟩ := suffix6 h.base
    let tail := extraBytes (h.base.flag 2) h.extra ++ textBytes (h.base.flag 3) h.name ++
      textBytes (h.base.flag 4) h.comment
    have suffix := (rest h.base.flags tail).mpr
      ⟨_,_,_,valid.2.1,valid.2.2.1,valid.2.2.2,rfl⟩
    refine ⟨a,tail,sz,suffix,?_⟩
    apply List.append_cancel_left (as := opening h.base.flags)
    rw [← eq]
    simp [Header.core,tail,head,List.append_assoc]

theorem beginning (ok : f.toNat < 32) :
    (beginAt f).Accept xs ↔ ∃ h : Header, h.Valid ∧ h.base.flags = f ∧
      h.bytes = opening f ++ xs := by
  constructor
  · rintro ⟨data,raw,rfl⟩
    obtain ⟨h,valid,same,core⟩ := (raw_iff ok).mp raw
    exact ⟨_,valid,same,by rw [Header.bytes,Header.trailer,core,Base.flag,same,mark,List.append_assoc]⟩
  · rintro ⟨h,valid,rfl,eq⟩
    obtain ⟨data,core⟩ : ∃ data, h.core = opening h.base.flags ++ data := by
      obtain ⟨front,_,found⟩ := suffix6 h.base
      rw [Header.core,found]
      simp only [List.append_assoc];exact ⟨_,rfl⟩
    refine ⟨data,(raw_iff ok).mpr ⟨_,valid,rfl,core⟩,?_⟩
    apply List.append_cancel_left (as := opening h.base.flags)
    rw [← eq,Header.bytes,Header.trailer,core,Base.flag,mark,List.append_assoc]

theorem whole (xs : Bytes) :
    Whole xs ↔ ∃ (f : UInt8) (rest : Bytes), f.toNat < 32 ∧ xs = opening f ++ rest ∧ (beginAt f).Accept rest := by
  rw [present]
  constructor
  · rintro ⟨h,valid,rfl⟩
    obtain ⟨a,_,head⟩ := suffix6 h.base
    have flag := valid.1.1
    obtain ⟨tail,eq⟩ : ∃ tail, h.bytes = opening h.base.flags ++ tail := by
      rw [Header.bytes,Header.core,head]
      simp only [List.append_assoc];exact ⟨_,rfl⟩
    exact ⟨_,_,flag,eq,(beginning flag).mpr ⟨_,valid,rfl,eq⟩⟩
  · rintro ⟨f,rest,flag,rfl,good⟩
    obtain ⟨h,valid,_,eq⟩ := (beginning flag).mp good
    exact ⟨h,valid,eq.symm⟩

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language

def layout (f : UInt8) :=
  (f.toNat.testBit 1,f.toNat.testBit 2,number (f.toNat.testBit 3) (f.toNat.testBit 4))

def flags (crc extra : Bool) (m : Nat) :=
  ((List.range 32).map UInt8.ofNat).filter (fun b => layout b == (crc,extra,m))

theorem count_raw : ∀ b ∈ (List.range 32).map UInt8.ofNat, (stage b).m < 3 := by
  decide +kernel

theorem sizes : ∀ c ∈ [false,true], ∀ x ∈ [false,true],
    (flags c x 0).length = 2 ∧ (flags c x 1).length = 4 ∧ (flags c x 2).length = 2 := by
  decide +kernel

end RCompress.Gzip.Resume.Language
