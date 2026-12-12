import RCompress.Formats.Zstd.Indexed
import RCompress.Formats.Zstd.Literals
import RCompress.Formats.Zstd.Section
import RCompress.Formats.Zstd.Plain

namespace RCompress.Zstd

structure Tracks where
  repeats : Repeats := initial
  tree : Option Huffman.Book := none
  tables : Option Seq.Tables := none

def noTracks : Tracks := {}

inductive Part (c : Context) (old : Tracks) (history : Bytes) : Block → Bytes → Tracks → Prop where
  | raw {b out} : Plain b out → out.length ≤ blockLimit c.window → Part c old history b out old
  | coded {b : Block} {a z pool book qs tables out r} :
      b.kind = 2 → b.payload = a ++ z →
      Literals.Section old.tree pool book a →
      Seq.Section old.tables qs tables z →
      Executes c old.repeats history pool qs out r → out.length ≤ blockLimit c.window →
      Part c old history b out ⟨r,book,tables⟩

def part (c : Context) (old : Tracks) (history : Bytes) (k : Nat) (b : Block) :
    Option (Bytes × Tracks) := do
  let cap := min k (blockLimit c.window)
  if b.kind = 2 then
    let (pool,tree,rest) ← Literals.read old.tree cap b.payload
    let (seqs,tables) ← Seq.readSection old.tables rest
    let (out,r) ← executeIndexed c old.repeats history pool cap seqs
    return (out,⟨r,tree,tables⟩)
  else
    let out ← plainBlock cap b
    return (out,old)

variable {c : Context} {old new : Tracks} {h out : Bytes} {b : Block} {k : Nat}

theorem part_iff :
    part c old h k b = some (out,new) ↔ Part c old h b out new ∧ out.length ≤ k := by
  constructor
  · intro got
    unfold part at got
    simp only [indexed_eq] at got
    split at got
    next kind =>
      obtain ⟨⟨pool,tree,rest⟩,lit,more⟩ := Option.bind_eq_some_iff.mp got
      obtain ⟨⟨seqs,tables⟩,sectionEq,last⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨⟨xs,r⟩,exe,done⟩ := Option.bind_eq_some_iff.mp last
      cases done
      obtain ⟨_,a,book,eq⟩ := Literals.exact_read.mp lit
      obtain ⟨ok,le⟩ := execute_iff.mp exe
      exact ⟨.coded kind eq book (Seq.section_exact.mp sectionEq) ok (Nat.le_trans le (Nat.min_le_right ..)),Nat.le_trans le (Nat.min_le_left ..)⟩
    next =>
      obtain ⟨xs,p,done⟩ := Option.bind_eq_some_iff.mp got
      cases done
      obtain ⟨ok,le⟩ := (plain_exact ..).mp p
      exact ⟨.raw ok (by omega),by omega⟩
  · rintro ⟨spec,le⟩
    cases spec with
    | raw raw cap =>
      have kind : b.kind ≠ 2 := by cases raw <;> simp
      have result := (plain_exact ..).mpr ⟨raw,Nat.le_min.mpr ⟨le,cap⟩⟩
      simp [part,kind,result]
    | @coded a z pool book qs tables out r kind eq lit codes run cap =>
      have admitted := Nat.le_min.mpr ⟨le,cap⟩
      have earlier : pool.length ≤ min k (blockLimit c.window) := by
        rw [run.account] at admitted
        omega
      have first := (Literals.exact_read (xs := b.payload) (tail := z)).mpr ⟨earlier,a,lit,eq⟩
      simp only [part,indexed_eq,kind,↓reduceIte,first,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
        Seq.section_exact.mpr codes,run.complete admitted]

inductive Decoded (c : Context) : Tracks → Bytes → List Block → Bytes → Tracks → Prop where
  | nil (s h) : Decoded c s h [] [] s
  | cons {s u t h b bs a z} : Part c s h b a u →
    Decoded c u (h ++ a) bs z t → Decoded c s h (b :: bs) (a ++ z) t

def blocks (c : Context) (s : Tracks) (h : Bytes) (k : Nat) :
    List Block → Option (Bytes × Tracks)
  | [] => some ([],s)
  | b :: bs => do
    let (a,u) ← part c s h k b
    let (z,v) ← blocks c u (h ++ a) (k-a.length) bs
    return (a ++ z,v)

variable {bs : List Block}

theorem blocks_exact :
    blocks c old h k bs = some (out,new) ↔ Decoded c old h bs out new ∧ out.length ≤ k := by
  constructor
  · intro e
    induction bs generalizing k old h out with
    | nil => cases e; exact ⟨.nil ..,Nat.zero_le _⟩
    | cons b bs ih =>
      rw [blocks] at e
      obtain ⟨⟨a,u⟩,head,step⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨⟨_,_⟩,tail,done⟩ := Option.bind_eq_some_iff.mp step
      cases done
      obtain ⟨x,xlen⟩ := part_iff.mp head
      obtain ⟨y,ylen⟩ := ih tail
      exact ⟨.cons x y,by rw [List.length_append]; omega⟩
  · rintro ⟨ok,le⟩
    induction ok generalizing k with
    | nil => rfl
    | @cons s u t h b bs a z head _ ih =>
      rw [List.length_append] at le
      have x := (part_iff (k := k)).mpr ⟨head,by omega⟩
      have y := ih (k := k-a.length) (by omega)
      simp only [blocks,x,Option.bind_eq_bind,Option.bind_some,y,Option.pure_def]

theorem Decoded.size (ok : Decoded c old h bs out new) :
    out.length ≤ bs.length * blockLimit c.window := by
  induction ok with
  | nil => simp
  | @cons s u t h b bs a z first _ ih =>
    have limit : a.length ≤ blockLimit c.window := by
      cases first with
      | raw _ le | coded _ _ _ _ _ le => exact le
    rw [List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem Decoded.join {left right : List Block} {a z : Bytes} {mid : Tracks}
    (first : Decoded c old h left a mid) (second : Decoded c mid (h ++ a) right z new) :
    Decoded c old h (left ++ right) (a ++ z) new := by
  induction first with
  | nil => simpa using second
  | cons one _ ih =>
    rw [List.cons_append,List.append_assoc]
    exact .cons one (ih (by simpa using second))

end RCompress.Zstd
