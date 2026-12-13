import RCompress.Formats.Zstd.Dictionary

namespace RCompress.Zstd.Dict
open Wire

/-- The entropy state and its separately chosen spellings. The
    serialized column order is OF, ML, LL. -/
structure Tables where
  book : Huffman.Book
  seq : Seq.Tables

structure Spelling where
  tree : Bytes
  offsets : Bytes
  matchesWire : Bytes
  literals : Bytes
  deriving BEq,Repr

structure Sends (s : Spelling) (t : Tables) : Prop where
  tree : Huffman.BookSpec t.book s.tree
  offsets : Seq.ColumnSpec Seq.ofc none 2 t.seq.off s.offsets
  matchLengths : Seq.ColumnSpec Seq.ml none 2 t.seq.ml s.matchesWire
  literalLengths : Seq.ColumnSpec Seq.ll none 2 t.seq.ll s.literals

def Spelling.size (s : Spelling) :=
  s.tree.length+s.offsets.length+s.matchesWire.length+s.literals.length

structure Content where
  id : Nat
  repeats : Repeats
  data : Bytes
  deriving Repr,BEq

def Content.value (c : Content) (t : Tables) : Dictionary :=
  ⟨c.id,c.data,⟨c.repeats,some t.book,some t.seq⟩⟩

def Content.emit (c : Content) (s : Spelling) : Bytes :=
  little 4 0xec30a437 ++ little 4 c.id ++ s.tree ++ s.offsets ++ s.matchesWire ++ s.literals ++
    little 4 c.repeats.first ++ little 4 c.repeats.second ++ little 4 c.repeats.third ++ c.data

def Content.size (c : Content) (k : Nat) := 20+k+c.data.length

theorem length (c : Content) (s : Spelling) : (c.emit s).length = c.size s.size := by
  simp only [Content.emit,Content.size,Spelling.size,List.length_append,little_length];omega

def Content.bounds (c : Content) :=
  0 < c.id ∧ c.id < 2^32 ∧ c.repeats.first < 2^32 ∧ c.repeats.second < 2^32 ∧
    c.repeats.third < 2^32

def Content.admissible (c : Content) (rule : WindowRule) (k : Nat) :=
  c.bounds ∧ repeatOK rule (c.size k) c.data.length c.repeats.first ∧
    repeatOK rule (c.size k) c.data.length c.repeats.second ∧
    repeatOK rule (c.size k) c.data.length c.repeats.third

instance (c : Content) (rule : WindowRule) (k : Nat) : Decidable (c.admissible rule k) := by
  unfold Content.admissible Content.bounds;infer_instance

def write (rule : WindowRule) (c : Content) (s : Spelling) (t : Tables)
    (_ : Sends s t) : Option Bytes :=
  if c.admissible rule s.size then some (c.emit s) else none

variable {s : Spelling} {t : Tables} {r : WindowRule} {c : Content} {xs : Bytes} {d : Dictionary}

theorem pack (tables : Sends s t) (ok : c.admissible r s.size) :
    Formatted r (c.value t) (c.emit s) := by
  obtain ⟨⟨lo,id,first,second,third⟩,a,b,z⟩ := ok
  refine .dict (leField_iff.mpr ⟨by decide,rfl⟩) (leField_iff.mpr ⟨id,rfl⟩)
    lo tables.tree tables.offsets tables.matchLengths tables.literalLengths
    (leField_iff.mpr ⟨first,rfl⟩) (leField_iff.mpr ⟨second,rfl⟩)
    (leField_iff.mpr ⟨third,rfl⟩) ?_
  change ∀ v ∈ _, repeatOK r (c.emit s).length c.data.length v
  rw [length]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  exact ⟨a,b,z⟩

theorem inverts (tables : Sends s t) (written : write r c s t tables = some xs) :
    readDictionary r xs = some (c.value t) := by
  rw [write] at written;split at written
  next good => cases written;exact dictionary_iff.mpr (pack tables good)
  next => contradiction

theorem complete :
    Formatted r d xs ↔ ∃ c : Content, ∃ s t, Sends s t ∧ c.admissible r s.size ∧
      d = c.value t ∧ xs = c.emit s := by
  constructor
  · intro valid
    cases valid with
    | @dict tag idBytes tree off ml ll x y z data id a b u book ot mt lt
        magic identifier lo huff os ms ls one two three fits =>
      obtain ⟨_,rfl⟩ := leField_iff.mp magic
      obtain ⟨idOK,rfl⟩ := leField_iff.mp identifier
      obtain ⟨ha,rfl⟩ := leField_iff.mp one
      obtain ⟨hb,rfl⟩ := leField_iff.mp two
      obtain ⟨hu,rfl⟩ := leField_iff.mp three
      let c := Content.mk id ⟨a,b,u⟩ data
      let s := Spelling.mk tree off ml ll
      refine ⟨c,s,⟨book,⟨lt,ot,mt⟩⟩,⟨huff,os,ms,ls⟩,?_,rfl,rfl⟩
      change ∀ v ∈ [a,b,u], repeatOK r (c.emit s).length data.length v at fits
      rw [length] at fits
      exact ⟨⟨lo,idOK,ha,hb,hu⟩,fits _ (by simp [c]),fits _ (by simp [c]),fits _ (by simp [c])⟩
  · rintro ⟨_,_,_,tables,ok,rfl,rfl⟩;exact pack tables ok

end RCompress.Zstd.Dict
