import RCompress.Formats.Container.PaddingCoalesce

namespace RCompress.Container.Tiles.Group

def Part.chunk : Part → Chunk
  | .pad n => Pad.chunk n
  | .resource b => Chunk.make (piece (some b))

theorem serialized {ps : List Part} (ok : ∀ p ∈ ps, Allowed p) :
    Chunk.parser.Sequence (ps.map Part.chunk) (render ps) := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp ok
    apply Wire.ByteGrammar.Sequence.cons _ (ih tail)
    cases p with
    | pad n => exact (Pad.written first.1 first.2).1
    | resource b =>
      have h := Chunk.written (writable (some b))
      rw [Scanner.spell] at h
      exact h

theorem skip (n k : Nat) (ts : Word) :
    entries k (List.replicate n none ++ ts) = entries (k+n) ts := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,entries,ih]
    rw [Nat.add_right_comm,Nat.add_assoc]

theorem layout {ps : List Part} (ok : ∀ p ∈ ps, Allowed p) (k : Nat) :
    let cs := locate k (ps.map Part.chunk)
    cs.filterMap Located.entry = entries k (expand ps) ∧ cs.findSome? Located.echo = none := by
  induction ps generalizing k with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp ok
    change _ ∧ _
    rw [List.map_cons,locate,List.filterMap_cons,List.findSome?_cons,expand,List.flatMap_cons]
    cases p with
    | pad n =>
      have len : (Pad.chunk n).size = n := by
        have emit := Pad.written first.1 first.2
        exact (Chunk.parser_iff.mp emit.1).length.symm.trans emit.2
      rw [Part.chunk,len,Part.tiles,skip]
      exact ih tail _
    | resource b =>
      rw [Part.chunk,cost,address]
      obtain ⟨eq,none⟩ := ih tail (k+4)
      exact ⟨congrArg (List.cons _) eq,none⟩

end RCompress.Container.Tiles.Group

namespace RCompress.Container.Tiles.Group

def frame (c : Convention) (ts : Word) : Frame :=
  ⟨c.encode true,Chunk.make (piece (some false)) :: (pack ts).map Part.chunk⟩

theorem admit {ts : Word} (hi : span ts ≤ 2^63+8) : ∀ p ∈ pack ts, Allowed p :=
  ready (normalized ts 0) (by change span (expand (pack ts)) ≤ _;rwa [inverse])

theorem parse (c : Convention) {ts : Word} (hi : span ts ≤ 2^63+8) :
    Frame.parse (start c ts) = some (frame c ts) := by
  apply Frame.parse_iff.mpr
  refine ⟨(c.inverse true).2,_,.cons (Chunk.written (writable (some false)))
    (serialized (admit hi)),?_⟩
  simp [frame,start,initial,source,Frame.put]
  rfl

theorem directory (c : Convention) {ts : Word} (hi : span ts ≤ 2^63+8) :
    expected (frame c ts).entries = Builder.dir (source ts) := by
  obtain ⟨eq,no⟩ := layout (admit hi) 9
  rw [inverse] at eq
  rw [Tiles.directory,expected,Frame.entries,frame,offsets_eq]
  simp only [locate,List.filterMap_cons,List.findSome?_cons,address,cost,eq,no]
  rfl

theorem same_tail (p : Policy) (s : Brotli.Standard) {ts : Word} (ok : Room (span ts))
    (tail : Bytes) :
    Gaps.Accept p s (start p.profile.convention ts) tail =
    Gaps.Accept p s (initial p.profile.convention ts) tail := by
  have cap := ok.cap
  simp only [Gaps.Accept,Container.unpack,equivalent p s 0 _ ts (by omega)]

theorem separate (p : Policy) (s : Brotli.Standard) {ts us : Word}
    (left : Room (span ts)) (right : Room (span us)) :
    Gaps.Accept p s (start p.profile.convention ts) (Trailing.appendix (source us)) ↔ ts = us := by
  rw [same_tail p s left]
  exact universal_tail p s left right

end RCompress.Container.Tiles.Group

namespace RCompress.Container.Tiles.Group

def inspect (x : Chunk) : Word :=
  match x.value with
  | .padding _ => List.replicate x.size none
  | .content h _ _ => [some (decide (h = header true))]
  | _ => []

theorem one {p : Part} (ok : Allowed p) : inspect p.chunk = p.tiles := by
  cases p with
  | pad n =>
    have emit := Pad.written ok.1 ok.2
    have len := (Chunk.parser_iff.mp emit.1).length.symm.trans emit.2
    change List.replicate (Pad.chunk n).size none = _
    rw [len];rfl
  | resource b => cases b <;> decide +kernel

theorem every {ps : List Part} (ok : ∀ p ∈ ps, Allowed p) :
    (ps.map Part.chunk).flatMap inspect = expand ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h := List.forall_mem_cons.mp ok
    rw [List.map_cons,List.flatMap_cons,one h.1,ih h.2]
    rfl

def read (c : Convention) (xs : Bytes) : Option Word := do
  let f ← Frame.parse xs
  let ts := f.chunks.tail.flatMap inspect
  if start c ts = xs then return ts else none

theorem direct (c : Convention) {ts : Word} (hi : span ts ≤ 2^63+8) :
    read c (start c ts) = some ts := by
  simp only [read,parse c hi,Option.bind_eq_bind,Option.bind_some,frame,List.tail_cons,
    every (admit hi),inverse,↓reduceIte]
  rfl

theorem exact (c : Convention) (xs : Bytes) {ts : Word} (hi : span ts ≤ 2^63+8) :
    read c xs = some ts ↔ start c ts = xs := by
  refine ⟨fun ok => ?_,by rintro rfl;exact direct c hi⟩
  rw [read] at ok
  obtain ⟨f,_,hit⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at hit
  split at hit
  next yes => cases hit;exact yes
  next => contradiction

end RCompress.Container.Tiles.Group

namespace RCompress.Container.Tiles.Group

def Sufficient (p : Policy) (s : Brotli.Standard) (n slots : Nat) :=
  ∃ (encode : Bytes → Nat) (resume : Nat → Bytes → Bool),
    ∀ ts : Aggregate.Family n,
      let xs := start p.profile.convention ts.val
      encode xs < slots ∧ ∀ tail, resume (encode xs) tail = Gaps.Accept p s xs tail

theorem minimum_states (p : Policy) (s : Brotli.Standard) {n slots : Nat} (ok : Room n) :
    Sufficient p s n slots ↔ Aggregate.offset (n+1) ≤ slots := by
  rw [← Aggregate.minimum p s ok]
  constructor
  · rintro ⟨encode,resume,law⟩
    refine ⟨fun ts => encode (start p.profile.convention ts.val),resume,fun ts => (law ts).1,?_⟩
    intro ts tail
    exact ((law ts).2 tail).trans (same_tail p s (Aggregate.fits ok ts) _)
  · intro fits
    have le := (Aggregate.minimum p s ok).mp fits
    refine ⟨fun xs => Aggregate.save ((read p.profile.convention xs).getD []),
      fun i => Gaps.Accept p s (start p.profile.convention ((Aggregate.numbers n).unrank i).val),
      ?_⟩
    intro ts
    have hi : span ts.val ≤ 2^63+8 := by have := (Aggregate.fits ok ts).cap;omega
    simp only [direct _ hi,Option.getD_some]
    have eq : (Aggregate.numbers n).unrank (Aggregate.save ts.val) = ts :=
      (Aggregate.numbers n).decode ts
    rw [eq]
    exact ⟨Nat.lt_of_lt_of_le ((Aggregate.numbers n).bound ts) le,fun _ => rfl⟩

theorem bits (p : Policy) (s : Brotli.Standard) {n : Nat} (ok : Room n) (w : Nat) :
    Sufficient p s n (2^w) ↔ Aggregate.need n ≤ w := by
  rw [minimum_states p s ok,Aggregate.exact (by have := ok.cap;omega)]

end RCompress.Container.Tiles.Group
