import RCompress.Formats.Zstd.Decoder

namespace RCompress.Zstd.Catalogue.Relabel

def treeKey (b : Huffman.Book) := (b.widths,b.depth)

def signature (d : Dictionary) :=
  (d.tracks.repeats,d.tracks.tree.map treeKey,d.tracks.tables,d.content)

def Equivalent (p q : Policy) (src dst : Nat) :=
  p.rule = q.rule ∧ ∃ a b, chooseDictionary p src = some a ∧
    chooseDictionary q dst = some b ∧ a.tracks = b.tracks ∧ a.content = b.content

def compatible (p q : Policy) (src dst : Nat) : Bool :=
  if p.rule = q.rule then
    match chooseDictionary p src,chooseDictionary q dst with
    | some a,some b => decide (signature a = signature b)
    | _,_ => false
  else false

theorem books (x y : Option Huffman.Book) :
    x.map treeKey = y.map treeKey ↔ x = y := by
  cases x with
  | none => cases y <;> simp
  | some a =>
    cases y with
    | none => simp
    | some b => cases a;cases b;simp [treeKey]

theorem components (a b : Dictionary) :
    signature a = signature b ↔ a.tracks = b.tracks ∧ a.content = b.content := by
  rcases a with ⟨_,_,⟨_,_,_⟩⟩
  rcases b with ⟨_,_,⟨_,_,_⟩⟩
  simp only [signature,Prod.mk.injEq,books,Tracks.mk.injEq,and_assoc]

theorem compatibleIff (p q : Policy) (src dst : Nat) :
    compatible p q src dst ↔ Equivalent p q src dst := by
  unfold compatible Equivalent
  split
  next same =>
    cases chooseDictionary p src <;> cases chooseDictionary q dst <;> simp [same,components]
  next other => simp [other]

theorem compose {p q r : Policy} {i j k : Nat}
    (first : Equivalent p q i j) (second : Equivalent q r j k) : Equivalent p r i k := by
  obtain ⟨one,a,b,l,x,tracks,data⟩ := first
  obtain ⟨two,d,e,y,u,next,more⟩ := second
  cases Option.some.inj (x.symm.trans y)
  exact ⟨one.trans two,a,e,l,u,tracks.trans next,data.trans more⟩

end RCompress.Zstd.Catalogue.Relabel
