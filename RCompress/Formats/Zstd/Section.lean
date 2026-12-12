import RCompress.Formats.Zstd.SeqHeader

namespace RCompress.Zstd.Seq
open Wire FSE

def Modes (l o m : Nat) (bs : Bytes) : Prop :=
  l < 4 ∧ o < 4 ∧ m < 4 ∧ LEField 1 (64*l + 16*o + 4*m) bs

inductive TablesSpec (prior : Option Tables) : Tables → Bytes → Prop where
  | tables {l o m flags a b c x y z} : Modes l o m flags →
    ColumnSpec ll (prior.map Triple.ll) l x a →
    ColumnSpec ofc (prior.map Triple.off) o y b →
    ColumnSpec ml (prior.map Triple.ml) m z c →
    TablesSpec prior ⟨x,y,z⟩ (flags ++ a ++ b ++ c)

def readTables (prior : Option Tables) (xs : Bytes) : Option (Tables × Bytes) := do
  let (mode,r) ← readLittle 1 xs
  if mode % 4 = 0 then
    let (x,r) ← readColumn ll (prior.map Triple.ll) (mode/64) r
    let (y,r) ← readColumn ofc (prior.map Triple.off) (mode/16%4) r
    let (z,r) ← readColumn ml (prior.map Triple.ml) (mode/4%4) r
    return (⟨x,y,z⟩, r)
  else none

variable {xs tail : Bytes} {prior new : Option Tables} {ts : Tables} {qs : List Sequence}

theorem tables_iff :
    readTables prior xs = some (ts,tail) ↔ ∃ front, TablesSpec prior ts front ∧ xs = front ++ tail := by
  constructor
  · intro h
    obtain ⟨⟨mode,r⟩,header,more⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨fit,rfl⟩ := readLittle_iff.mp header
    dsimp only at more
    split at more
    next zero =>
      obtain ⟨⟨_,_⟩,aa,more⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨⟨_,_⟩,bb,more⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨⟨_,_⟩,cc,more⟩ := Option.bind_eq_some_iff.mp more
      cases more
      obtain ⟨_,a,rfl⟩ := column_iff.mp aa
      obtain ⟨_,b,rfl⟩ := column_iff.mp bb
      obtain ⟨_,c,rfl⟩ := column_iff.mp cc
      have spec : Modes (mode/64) (mode/16%4) (mode/4%4) (little 1 mode) := by
        refine ⟨by omega,by omega,by omega,?_⟩
        rw [show 64*(mode/64) + 16*(mode/16%4) + 4*(mode/4%4) = mode by omega]
        exact leField_iff.mpr ⟨fit,rfl⟩
      exact ⟨_,.tables spec a b c,by simp⟩
    next => contradiction
  · rintro ⟨front,spec,rfl⟩
    cases spec with
    | @tables l o m flags a b c x y z modes xx yy zz =>
      obtain ⟨llim,olim,mlim,field⟩ := modes
      obtain ⟨fit,rfl⟩ := leField_iff.mp field
      let mode := 64*l + 16*o + 4*m
      have tag : mode % 4 = 0 := by unfold mode; omega
      have lcode : mode / 64 = l := by unfold mode; omega
      have ocode : mode / 16 % 4 = o := by unfold mode; omega
      have mcode : mode / 4 % 4 = m := by unfold mode; omega
      have h1 := (column_iff (xs := a ++ (b ++ (c ++ tail))) (tail := b ++ (c ++ tail))).mpr
        ⟨_,xx,rfl⟩
      have h2 := (column_iff (xs := b ++ (c ++ tail)) (tail := c ++ tail)).mpr ⟨_,yy,rfl⟩
      have h3 := (column_iff (xs := c ++ tail) (tail := tail)).mpr ⟨_,zz,rfl⟩
      unfold mode at tag lcode ocode mcode
      simp only [readTables,List.append_assoc,readLittle_emit fit,Option.bind_eq_bind,
        Option.bind_some,tag,↓reduceIte,lcode,ocode,mcode,h1,h2,h3,Option.pure_def]

inductive Section (prior : Option Tables) : List Sequence → Option Tables → Bytes → Prop where
  | none {b} : Amount 0 b → Section prior [] prior b
  | some {n ts count header bits qs} : 0 < n → Amount n count → TablesSpec prior ts header →
      Payload ts n qs bits → Section prior qs (some ts) (count ++ header ++ bits)

def readSection (prior : Option Tables) (xs : Bytes) : Option (List Sequence × Option Tables) := do
  let (n,r) ← readAmount xs
  if n = 0 then
    if r = [] then some ([],prior) else none
  else
    let (ts,bits) ← readTables prior r
    let qs ← decodePayload ts n bits
    return (qs,some ts)

theorem section_exact :
    readSection prior xs = some (qs,new) ↔ Section prior qs new xs := by
  constructor
  · intro eq
    obtain ⟨⟨n,r⟩,count,e⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨_,size,rfl⟩ := amount_iff.mp count
    dsimp only at e
    split at e
    next zero =>
      subst n
      split at e
      next empty =>
        subst r
        cases e
        rw [List.append_nil]
        exact .none size
      next => contradiction
    next pos =>
      obtain ⟨⟨t,bits⟩,tables,rest⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨_,head,rfl⟩ := tables_iff.mp tables
      obtain ⟨_,payload,result⟩ := Option.bind_eq_some_iff.mp rest
      cases result
      rw [← List.append_assoc]
      exact .some (by omega) size head (payload_exact.mp payload)
  · intro ok
    cases ok with
    | @none b amount =>
      have read := amount.read []
      rw [List.append_nil] at read
      simp [readSection,read]
    | @some n ts count header bits qs pos amount tables payload =>
      have flag := (tables_iff (xs := header ++ bits) (tail := bits)).mpr ⟨_,tables,rfl⟩
      simp [readSection,amount.read,Nat.ne_of_gt pos,flag,payload_exact.mpr payload]

/-- Canonical nonempty section using the predefined tables. -/
def standard (qs : List Sequence) : Option Bytes := do
  if 0 < qs.length ∧ qs.length < 98048 then
    let bits ← encodePayload defaults qs
    return writeAmount qs.length ++ [0] ++ bits
  else none

theorem standard_spec (e : standard qs = some xs) (prior : Option Tables) :
    Section prior qs (some defaults) xs := by
  rw [standard] at e
  split at e
  next len =>
    obtain ⟨_,got,done⟩ := Option.bind_eq_some_iff.mp e
    cases done
    have flag : Modes 0 0 0 [0] := by unfold Modes LEField; decide +kernel
    have header : TablesSpec prior defaults [0] :=
      .tables (a := []) (b := []) (c := []) flag .predefined .predefined .predefined
    exact .some len.1 (amount_spec len.2) header (encodePayload_valid defaults_size got)
  next => contradiction

end RCompress.Zstd.Seq
