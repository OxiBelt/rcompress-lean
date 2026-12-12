import RCompress.Formats.Zstd.DecodeBlocks

namespace RCompress.Zstd
open Wire

structure Dictionary where
  id : Nat
  content : Bytes
  tracks : Tracks

def emptyDictionary : Dictionary := ⟨0,[],noTracks⟩

def rawDictionary (xs : Bytes) : Option Dictionary :=
  if 8 ≤ xs.length then some ⟨0,xs,noTracks⟩ else none

theorem raw_dictionary_iff {xs : Bytes} {d : Dictionary} :
    rawDictionary xs = some d ↔ 8 ≤ xs.length ∧ d = ⟨0,xs,noTracks⟩ := by
  unfold rawDictionary
  split <;> simp_all [eq_comm] <;> omega

def repeatOK (rule : WindowRule) (total content d : Nat) : Prop :=
  0 < d ∧ match rule with
  | .rfc => d < total
  | .inclusive => d ≤ content

instance (rule : WindowRule) (total content d : Nat) : Decidable (repeatOK rule total content d) := by
  cases rule <;> unfold repeatOK <;> simp only <;> infer_instance

/-- The dictionary table order differs from the sequence-header order. -/
inductive Formatted (rule : WindowRule) : Dictionary → Bytes → Prop where
  | dict {tag idBytes tree off ml ll x y z content : Bytes} {id a b c : Nat} {book ot mt lt}
    (magic : LEField 4 0xec30a437 tag) (identifier : LEField 4 id idBytes)
    (nonzero : 0 < id) (huff : Huffman.BookSpec book tree)
    (ofTable : Seq.ColumnSpec Seq.ofc none 2 ot off)
    (mlTable : Seq.ColumnSpec Seq.ml none 2 mt ml)
    (llTable : Seq.ColumnSpec Seq.ll none 2 lt ll)
    (one : LEField 4 a x) (two : LEField 4 b y) (three : LEField 4 c z)
    (valid : ∀ d ∈ [a,b,c],
      repeatOK rule (tag ++ idBytes ++ tree ++ off ++ ml ++ ll ++ x ++ y ++ z ++ content).length
        content.length d) :
    Formatted rule ⟨id,content,⟨⟨a,b,c⟩,some book,some ⟨lt,ot,mt⟩⟩⟩
      (tag ++ idBytes ++ tree ++ off ++ ml ++ ll ++ x ++ y ++ z ++ content)

def readDictionary (rule : WindowRule) (xs : Bytes) : Option Dictionary := do
  let (tag,r) ← readLittle 4 xs
  let (id,r) ← readLittle 4 r
  if tag = 0xec30a437 ∧ 0 < id then
    let (book,r) ← Huffman.readBook r
    let (ot,r) ← Seq.readColumn Seq.ofc none 2 r
    let (mt,r) ← Seq.readColumn Seq.ml none 2 r
    let (lt,r) ← Seq.readColumn Seq.ll none 2 r
    let (a,r) ← readLittle 4 r
    let (b,r) ← readLittle 4 r
    let (c,content) ← readLittle 4 r
    if [a,b,c].all (fun d => decide (repeatOK rule xs.length content.length d)) then
      some ⟨id,content,⟨⟨a,b,c⟩,some book,some ⟨lt,ot,mt⟩⟩⟩
    else none
  else none

theorem dictionary_iff {rule : WindowRule} {xs : Bytes} {d : Dictionary} :
    readDictionary rule xs = some d ↔ Formatted rule d xs := by
  constructor
  · intro got
    obtain ⟨⟨tag,r⟩,h,step⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨⟨id,_⟩,idEq,more⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨fit,rfl⟩ := readLittle_iff.mp h
    obtain ⟨identifier,rfl⟩ := readLittle_iff.mp idEq
    dsimp only at more
    split at more
    next ok =>
      obtain ⟨rfl,pos⟩ := ok
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
        Huffman.book_iff,Seq.column_iff,readLittle_iff] at more
      obtain ⟨_,_,⟨_,book,rfl⟩,_,_,⟨_,ot,rfl⟩,_,_,⟨_,mt,rfl⟩,_,_,⟨_,lt,rfl⟩,
        _,_,⟨fa,rfl⟩,_,_,⟨fb,rfl⟩,_,_,⟨fc,rfl⟩,finish⟩ := more
      split at finish
      next valid =>
        cases finish
        have check := List.all_eq_true.mp valid
        have spec := Formatted.dict (rule := rule) (leField_iff.mpr ⟨fit,rfl⟩)
          (leField_iff.mpr ⟨identifier,rfl⟩) pos book ot mt lt
          (leField_iff.mpr ⟨fa,rfl⟩) (leField_iff.mpr ⟨fb,rfl⟩) (leField_iff.mpr ⟨fc,rfl⟩)
          (fun x hx => by simp only [List.append_assoc]; exact of_decide_eq_true (check x hx))
        simpa only [List.append_assoc] using spec
      next => contradiction
    next => contradiction
  · intro spec
    cases spec with
    | dict tag ident nonzero book ot mt lt one two three valid =>
      obtain ⟨tf,rfl⟩ := leField_iff.mp tag
      obtain ⟨idf,rfl⟩ := leField_iff.mp ident
      obtain ⟨a,rfl⟩ := leField_iff.mp one
      obtain ⟨b,rfl⟩ := leField_iff.mp two
      obtain ⟨c,rfl⟩ := leField_iff.mp three
      have huff {x bytes} (ok : Huffman.BookSpec x bytes) (tail : Bytes) :
          Huffman.readBook (bytes ++ tail) = some (x,tail) :=
        Huffman.book_iff.mpr ⟨_,ok,rfl⟩
      have col {cfg t bytes} (ok : Seq.ColumnSpec cfg none 2 t bytes) (tail : Bytes) :
          Seq.readColumn cfg none 2 (bytes ++ tail) = some (t,tail) :=
        Seq.column_iff.mpr ⟨_,ok,rfl⟩
      simp only [List.append_assoc] at valid
      simp only [readDictionary,List.append_assoc,readLittle_emit tf,readLittle_emit idf,
        Option.bind_eq_bind, Option.bind_some, nonzero,and_self,↓reduceIte,huff book,
        col ot,col mt,col lt,readLittle_emit a,readLittle_emit b,readLittle_emit c]
      rw [ite_eq_left (List.all_eq_true.mpr fun x hx => decide_eq_true (valid x hx))]

end RCompress.Zstd
