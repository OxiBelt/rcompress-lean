import RCompress.Formats.Container.Chunk

namespace RCompress.Container
open Wire ByteGrammar

def locateAux (rev : List Located) (start : Nat) : List Chunk → List Located
  | [] => rev.reverse
  | c::cs => locateAux (⟨start,c⟩::rev) (start+c.size) cs

def offsets (start : Nat) (cs : List Chunk) := locateAux [] start cs

theorem offsets_eq (start : Nat) (cs : List Chunk) : offsets start cs = locate start cs := by
  have aux (rev : List Located) (start : Nat) (cs : List Chunk) :
      locateAux rev start cs = rev.reverse ++ locate start cs := by
    induction cs generalizing start rev with
    | nil => simp [locateAux,locate]
    | cons c cs ih => rw [locateAux,ih];simp [locate]
  exact aux [] start cs

/-- Bit two has opposing meanings in RFC 9841 §§8.1 and 8.4.12.
    Encode the interpretations explicitly. -/
inductive Convention where
  | main
  | ordering
  deriving Repr, BEq, DecidableEq

def bitTwo (flags : UInt8) := decide (flags.toNat/4%2 = 1)

def Convention.footer (c : Convention) (flags : UInt8) :=
  match c with
  | .main => bitTwo flags
  | .ordering => !bitTwo flags

theorem incompatible (flags : UInt8) (actual : Bool) :
    ¬ (actual = Convention.main.footer flags ∧ actual = Convention.ordering.footer flags) := by
  simp [Convention.footer]

def Convention.encode (c : Convention) (footer : Bool) : UInt8 :=
  if c = .main then if footer then 4 else 0
  else if footer then 0 else 4

theorem Convention.inverse (c : Convention) (b : Bool) :
    c.footer (c.encode b) = b ∧ (c.encode b).toNat%4 = 0 := by
  cases c <;> cases b <;> decide

structure Frame where
  flags : UInt8
  chunks : List Chunk
  deriving Repr, BEq, DecidableEq

namespace Frame

def signature : Bytes := [0x91,0x0a,0x42,0x52]

def entries (f : Frame) := offsets 5 f.chunks

def size (f : Frame) := endOffset 5 f.chunks

def WireWord (f : Frame) (xs : Bytes) :=
  f.flags.toNat%4 = 0 ∧
  ∃ rest, Sequence Chunk.parser f.chunks rest ∧ xs = signature ++ (f.flags::rest)

def parse (xs : Bytes) : Option Frame := do
  let (_,_,flag::rest) ← (magic signature).run xs | none
  if flag.toNat%4 = 0 then
    let cs ← series Chunk.parser rest
    return ⟨flag,cs⟩
  else none

variable {f : Frame} {xs : Bytes}

theorem parse_iff : parse xs = some f ↔ WireWord f xs := by
  constructor
  · intro h
    obtain ⟨⟨⟨⟩,_,r⟩,hit,sub⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,raw,_,rfl⟩ := run_iff.mp hit
    obtain rfl := tag_iff.mp raw
    cases r with
    | nil => contradiction
    | cons flag rest =>
      dsimp only at sub
      split at sub
      next ok =>
        obtain ⟨cs,seq,eq⟩ := Option.bind_eq_some_iff.mp sub
        cases eq
        exact ⟨ok,_,(series_iff Chunk.positive).mp seq,rfl⟩
      next => contradiction
  · rintro ⟨version,rest,seq,rfl⟩
    simp [parse,emit (magic_accept signature),version,(series_iff Chunk.positive).mpr seq]

theorem WireWord.size_eq (ok : WireWord f xs) : f.size = xs.length := by
  obtain ⟨_,_,seq,rfl⟩ := ok
  rw [size,endOffset,actual_size seq,List.length_append,List.length_cons]
  change 5 + _ = 4 + _
  omega

theorem WireWord.count (ok : WireWord f xs) : f.chunks.length + 5 ≤ xs.length := by
  obtain ⟨_,_,seq,rfl⟩ := ok
  have := sequence_bound Chunk.positive seq
  rw [List.length_append,List.length_cons]
  change _ ≤ 4 + _
  omega

theorem WireWord.spans (ok : WireWord f xs) {item : Located} (mem : item ∈ f.entries) :
    ∃ a b c, Chunk.Word item.chunk b ∧ xs = a ++ b ++ c ∧ item.offset = a.length := by
  obtain ⟨_,_,seq,rfl⟩ := ok
  rw [entries,offsets_eq] at mem
  obtain ⟨a,b,c,h,rfl,pos⟩ := locate_step 5 seq mem
  exact ⟨signature ++ (f.flags::a),b,c,h,by simp [List.append_assoc],
    by rw [pos,List.length_append,List.length_cons];change 5 + _ = 4 + _;omega⟩

theorem WireWord.ordered (ok : WireWord f xs) :
    f.entries.Pairwise fun a b => a.offset + a.chunk.size ≤ b.offset := by
  obtain ⟨_,_,seq,_⟩ := ok
  rw [entries,offsets_eq]
  exact addresses _ seq

def put (flags : UInt8) (pieces : List Piece) :=
  signature ++ (flags :: pieces.flatMap Chunk.put)

theorem roundtrip {flags : UInt8} {pieces : List Piece} (version : flags.toNat%4 = 0)
    (ok : ∀ v ∈ pieces, Chunk.Writable v) :
    parse (put flags pieces) = some ⟨flags,pieces.map Chunk.make⟩ := by
  refine parse_iff.mpr ⟨version,pieces.flatMap Chunk.put,?_,rfl⟩
  induction pieces with
  | nil => exact .nil
  | cons v vs ih =>
    exact .cons (Chunk.written (ok _ (by simp))) (ih (fun x h => ok _ (List.mem_cons_of_mem _ h)))

end Frame
end RCompress.Container
