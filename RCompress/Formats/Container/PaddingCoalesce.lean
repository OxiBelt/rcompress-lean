import RCompress.Formats.Container.PaddingReplace

namespace RCompress.Container.Tiles.Group

inductive Part where
  | pad (span : Nat)
  | resource (hidden : Bool)
  deriving BEq, DecidableEq, Repr

def Part.tiles : Part → Word
  | .pad n => List.replicate n none
  | .resource b => [some b]

def expand (ps : List Part) := ps.flatMap Part.tiles

def flush : Nat → List Part → List Part
  | 0,ps => ps
  | n+1,ps => .pad (n+1)::ps

def build : Nat → Word → List Part
  | k,[] => flush k []
  | k,none::ts => build (k+1) ts
  | k,some b::ts => flush k (.resource b :: build 0 ts)

def pack := build 0

def Normal : Bool → List Part → Prop
  | _,[] => True
  | _,.resource _::ps => Normal false ps
  | seen,.pad n::ps => seen = false ∧ 0 < n ∧ Normal true ps

theorem right (k : Nat) (ts : Word) :
    expand (build k ts) = List.replicate k none ++ ts := by
  induction ts generalizing k with
  | nil => cases k <;> simp [build,flush,expand,Part.tiles]
  | cons t ts ih =>
    cases t with
    | none => rw [build,ih,List.replicate_succ',List.append_assoc];rfl
    | some b =>
      have h : expand (build 0 ts) = ts := ih 0
      cases k <;> simp [build,flush,expand,Part.tiles] at h ⊢ <;> simp [h]

theorem normalized (ts : Word) (k : Nat) : Normal false (build k ts) := by
  induction ts generalizing k with
  | nil => cases k <;> simp [build,flush,Normal]
  | cons t ts ih =>
    cases t with
    | none => exact ih _
    | some b => cases k <;> simp [build,flush,Normal,ih]

theorem inverse (ts : Word) : expand (pack ts) = ts := right 0 ts

theorem pads (k n : Nat) (ts : Word) :
    build k (List.replicate n none ++ ts) = build (k+n) ts := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,build,ih,Nat.add_right_comm,Nat.add_assoc]

theorem reset (ps : List Part) (normal : Normal false ps) : pack (expand ps) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [expand,List.flatMap_cons]
    cases p with
    | resource b =>
      change Part.resource b :: pack (expand ps) = _
      rw [ih normal]
    | pad n =>
      obtain ⟨_,pos,next⟩ := normal
      rw [pack,Part.tiles,pads,Nat.zero_add]
      cases n with
      | zero => contradiction
      | succ n =>
        cases ps with
        | nil => rfl
        | cons h ps =>
          cases h with
          | pad k => simp [Normal] at next
          | resource b =>
            change Part.pad (n+1)::pack (expand (.resource b::ps)) = _
            exact congrArg _ (ih next)

end RCompress.Container.Tiles.Group

namespace RCompress.Container.Tiles.Group

theorem charge (k : Nat) (ps : List Part) :
    (build k (expand ps)).length ≤ ps.length + if k = 0 then 0 else 1 := by
  induction ps generalizing k with
  | nil => cases k <;> simp [expand,build,flush]
  | cons p ps ih =>
    cases p with
    | pad n =>
      rw [expand,List.flatMap_cons,Part.tiles,pads,List.length_cons]
      have h := ih (k+n)
      unfold expand at h
      split at h <;> split <;> omega
    | resource b =>
      have h := ih 0
      simp only [↓reduceIte,Nat.add_zero] at h
      change (flush k (.resource b :: build 0 (expand ps))).length ≤ _
      cases k <;> simp [flush] <;> omega

theorem minimum {ts : Word} {ps : List Part} (ok : expand ps = ts) :
    (pack ts).length ≤ ps.length := by
  subst ts;simpa [pack] using charge 0 ps

theorem no_growth (ts : Word) : (pack ts).length ≤ ts.length := by
  let single : Tile → Part := fun t => match t with
    | none => .pad 1
    | some b => .resource b
  have eq : expand (ts.map single) = ts := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      cases t <;> exact congrArg (List.cons _) ih
  simpa using minimum eq

def Part.render : Part → Bytes
  | .pad n => Pad.put n
  | .resource b => Scanner.bytes (some b)

def render (ps : List Part) := ps.flatMap Part.render

def Allowed : Part → Prop
  | .pad n => 0 < n ∧ n ≤ 2^63+8
  | .resource _ => True

theorem repeated (n : Nat) : span (List.replicate n none) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,span,ih]

theorem ready {seen : Bool} {ps : List Part} (ok : Normal seen ps)
    (cap : span (expand ps) ≤ 2^63+8) : ∀ p ∈ ps, Allowed p := by
  induction ps generalizing seen with
  | nil => simp
  | cons p ps ih =>
    rw [List.forall_mem_cons]
    rw [expand,List.flatMap_cons,span_append] at cap
    cases p with
    | pad n =>
      rw [Part.tiles,repeated] at cap
      exact ⟨⟨ok.2.1,by omega⟩,ih ok.2.2 (by unfold expand;omega)⟩
    | resource b => exact ⟨trivial,ih ok (by unfold expand;omega)⟩

end RCompress.Container.Tiles.Group

namespace RCompress.Container.Tiles.Group
open RCompress.Container.Stream Pad.Exchange

theorem blanks (n : Nat) :
    Scanner.raw (List.replicate n none) = List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ]
    exact congrArg (List.cons 0) ih

theorem same {ps : List Part} (ok : ∀ p ∈ ps, Allowed p) :
    Same full (render ps) (Scanner.raw (expand ps)) ∧
      (render ps).length = span (expand ps) := by
  induction ps with
  | nil => exact ⟨refl full [],rfl⟩
  | cons p ps ih =>
    obtain ⟨first,later⟩ := List.forall_mem_cons.mp ok
    obtain ⟨tail,amount⟩ := ih later
    change Same full (p.render ++ render ps) (Scanner.raw (p.tiles++expand ps)) ∧
      (p.render++render ps).length = span (p.tiles++expand ps)
    have raw : Scanner.raw (p.tiles++expand ps) =
        Scanner.raw p.tiles ++ Scanner.raw (expand ps) := List.flatMap_append
    rw [raw,List.length_append,span_append,amount]
    cases p with
    | pad n =>
      obtain ⟨pos,hi⟩ := first
      rw [Part.render,Part.tiles,blanks,repeated,(Pad.written pos hi).2]
      have cap : Pad.payload n ≤ full := by
        have := (Pad.payload_cap pos hi).2.1
        unfold full;omega
      have shift : Same full (Pad.put n ++ render ps) (Pad.put n ++ Scanner.raw (expand ps)) :=
        before (Chunk.parser_iff.mp (Pad.written pos hi).1)
        (show (Pad.chunk n).payloadSize ≤ full from cap) tail
      have other : Same full (Pad.put n) (List.replicate n 0) :=
        exchange (Pad.Exchange.exact pos hi cap) (zeroes n pos)
        (by rw [(Pad.written pos hi).2,List.length_replicate])
      exact ⟨thenDo shift (suffix other _),rfl⟩
    | resource b =>
      have head := Chunk.parser_iff.mp (Chunk.written (writable (some b)))
      rw [Scanner.spell] at head
      have fit : (Chunk.make (piece (some b))).payloadSize ≤ full := by cases b <;> decide
      refine ⟨?_,by cases b <;> rfl⟩
      have h : Scanner.raw (Part.resource b).tiles = Scanner.bytes (some b) := by
        simp [Part.tiles,Scanner.raw]
      rw [h,Part.render]
      intro τ push
      exact before head fit tail push

def start (c : Convention) (ts : Word) := initial c [] ++ render (pack ts)

theorem checked (ts : Word) (hi : span ts ≤ 2^63+8) :
    Same full (render (pack ts)) (Scanner.raw ts) ∧ (render (pack ts)).length = span ts := by
  have h := same (ready (normalized ts 0) (by change span (expand (pack ts)) ≤ _;rwa [inverse]))
  change Same full (render (pack ts)) (Scanner.raw (expand (pack ts))) ∧
    (render (pack ts)).length = span (expand (pack ts)) at h
  rwa [inverse] at h

end RCompress.Container.Tiles.Group

namespace RCompress.Container.Tiles.Group
open RCompress.Container.Stream Pad.Exchange

theorem extent (c : Convention) (ts : Word) (hi : span ts ≤ 2^63+8) :
    (start c ts).length = 9+span ts := by
  rw [start,List.length_append,equal_length,(checked ts hi).2];rfl

theorem equivalent (p : Policy) (s : Brotli.Standard) (k : Nat) (c : Convention)
    (ts : Word) (hi : span ts ≤ 2^63+8) (tail : Bytes) :
    extract p s k (start c ts++tail) = extract p s k (initial c ts++tail) := by
  let intro := Chunk.put (Store.piece [])
  have fact := Chunk.parser_iff.mp (Chunk.written (Store.writable (xs := []) (by decide)))
  have cap : (Chunk.make (Store.piece [])).payloadSize ≤ full := by decide
  have law : Same full (intro ++ render (pack ts)) (intro ++ Scanner.raw ts) :=
    before fact cap (checked ts hi).1
  have wrap (xs : Bytes) : initial c [] ++ xs = openBytes (c.encode true) (intro++xs) := by
    simp [initial,Frame.put,source,openBytes,intro]
  rw [start,Scanner.emitted c ts,wrap,wrap]
  exact any_suffix law _ _ _ _ _

end RCompress.Container.Tiles.Group
