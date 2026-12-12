import RCompress.Core.FieldVector
import RCompress.Prefix.Counters
import RCompress.Formats.Deflate.Widths

namespace RCompress.Deflate.Dynamic
open Wire PrefixCode

/-- Complete codebooks with the singleton exceptions are the default.
    Expose the broader Kraft-consistent interpretation separately. -/
inductive Rule where
  | complete
  | canonical
  deriving DecidableEq, Repr

def permutation : List Nat := [16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]

def scatter (fields : List Nat) : List Nat :=
  (List.range 19).map fun s => (fields[permutation.idxOf s]?).getD 0

theorem order_permutation : permutation.Nodup ∧ permutation.length = 19 ∧
    (List.range 19).all (fun i => permutation.contains i) = true := by decide +kernel

structure Metadata where
  literals : Nat
  distances : Nat
  fields : List Nat
  safe : Fits (scatter fields) 7

def Metadata.valid (rule : Rule) (m : Metadata) :=
  257 ≤ m.literals ∧ m.literals ≤ 286 ∧ 1 ≤ m.distances ∧ m.distances ≤ 32 ∧
    4 ≤ m.fields.length ∧ m.fields.length ≤ 19 ∧ (∀ x ∈ m.fields, x < 8) ∧
    (rule = .canonical ∨ used (scatter m.fields) 7 = 128)

def Metadata.alphabet (m : Metadata) := fastBook .shorterFirst (scatter m.fields) m.safe

def Metadata.bits (m : Metadata) :=
  low 5 (m.literals-257) ++ low 5 (m.distances-1) ++ low 4 (m.fields.length-4) ++
  putFields 3 m.fields

def MetaSpec (rule : Rule) (m : Metadata) (bs : Bits) :=
  m.valid rule ∧ ∃ a b c d, Field 5 (m.literals-257) a ∧ Field 5 (m.distances-1) b ∧
    Field 4 (m.fields.length-4) c ∧ Fields 3 m.fields d ∧ bs = a ++ b ++ c ++ d

def readMeta (rule : Rule) (bs : Bits) : Option (Metadata × Bits) := do
  let (l,bs) ← readLow 5 bs
  let (d,bs) ← readLow 5 bs
  let (c,bs) ← readLow 4 bs
  if l > 29 then none else
    let (ws,tail) ← readFields 3 (c+4) bs
    if h : Fits (scatter ws) 7 then
      if rule = .canonical ∨ used (scatter ws) 7 = 128 then
        return (⟨l+257,d+1,ws,h⟩,tail)
      else none
    else none

variable {rule : Rule} {m : Metadata} {bs rest : Bits}

theorem meta_encoding : MetaSpec rule m bs ↔ m.valid rule ∧ bs = m.bits := by
  constructor
  · rintro ⟨valid,_,_,_,_,a,b,c,d,rfl⟩
    rw [(field_iff.mp a).2,(field_iff.mp b).2,(field_iff.mp c).2,(fields_shape.mp d).2]
    exact ⟨valid,rfl⟩
  · rintro ⟨valid,rfl⟩
    have ⟨_,_,_,_,_,_,fits,_⟩ := valid
    exact ⟨valid,_,_,_,_,field_iff.mpr ⟨by omega,rfl⟩,field_iff.mpr ⟨by omega,rfl⟩,
      field_iff.mpr ⟨by omega,rfl⟩,fields_shape.mpr ⟨fits,rfl⟩,rfl⟩

theorem meta_read (ok : m.valid rule) (rest : Bits) :
    readMeta rule (m.bits ++ rest) = some (m,rest) := by
  obtain ⟨lo,hi,dl,dh,cl,ch,values,complete⟩ := ok
  have l : m.literals-257 < 2^5 := by omega
  have d : m.distances-1 < 2^5 := by omega
  have c : m.fields.length-4 < 2^4 := by omega
  have data := (readFields_iff (bs := putFields 3 m.fields ++ rest) (rest := rest)
    (n := m.fields.length) (w := 3)).mpr ⟨rfl,values,rfl⟩
  simp only [Metadata.bits,List.append_assoc,readMeta,readLow_emit l,readLow_emit d,
    readLow_emit c,Option.bind_eq_bind,Option.bind_some,show ¬m.literals-257 > 29 by omega,
    ↓reduceIte,Nat.sub_add_cancel cl,data,dite_eq_left m.safe,ite_eq_left complete,
    Option.pure_def,Nat.sub_add_cancel lo,Nat.sub_add_cancel dl]

theorem meta_iff :
    readMeta rule bs = some (m,rest) ↔ ∃ front, MetaSpec rule m front ∧ bs = front ++ rest := by
  constructor
  · intro got
    obtain ⟨⟨l,_⟩,lit,h1⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨⟨d,_⟩,dist,h2⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨⟨c,_⟩,num,more⟩ := Option.bind_eq_some_iff.mp h2
    obtain ⟨lf,rfl⟩ := readLow_iff.mp lit
    obtain ⟨df,rfl⟩ := readLow_iff.mp dist
    obtain ⟨cf,rfl⟩ := readLow_iff.mp num
    dsimp only at more
    split at more
    next => contradiction
    next le =>
      obtain ⟨⟨fields,_⟩,ws,done⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨len,values,rfl⟩ := readFields_iff.mp ws
      dsimp only at done
      split at done
      next safe =>
        split at done
        next complete =>
          cases done
          refine ⟨_,meta_encoding.mpr ⟨?_,rfl⟩,?_⟩
          · simp only [Metadata.valid]
            exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,values,complete⟩
          · simp [Metadata.bits,len]
        next => contradiction
      next => contradiction
  · rintro ⟨_,spec,rfl⟩
    obtain ⟨valid,rfl⟩ := meta_encoding.mp spec
    exact meta_read valid _

theorem meta_size (m : Metadata) : m.bits.length = 14 + m.fields.length * 3 := by
  simp [Metadata.bits,putFields_len]
  omega

end RCompress.Deflate.Dynamic
