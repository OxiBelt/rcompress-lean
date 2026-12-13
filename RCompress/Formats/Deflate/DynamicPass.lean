import RCompress.Pipeline.DeflateReprice

namespace RCompress.Deflate.Reprice
open LZ RCompress.Deflate.Dynamic Wire

variable {h xs : Bytes} {k : Nat} {t : Task h xs}

def Task.start (t : Task h xs) (sorted : t.graph.Ordered) (coder : Describe.Coder) :=
  let solver := Bellman.intervals t.graph fixedPrice sorted
    (by rw [t.profile];exact fixed_ordered) (t.profile.symm ▸ Shortest.separate)
  learn t coder (Bellman.parse solver h.length) (Bellman.parse_valid ..)

def coder := Describe.Refit.coder false 8

def first (h xs : Bytes) (slots depth : Nat) :=
  (indexed h xs slots depth).start (Graph.order limits _ slots depth) coder

theorem first_path (h xs : Bytes) (slots depth : Nat) :
    (first h xs slots depth).tokens = (Training.shortest slots depth).tokens h xs := rfl

theorem first_size (h xs : Bytes) (slots depth : Nat) :
    (first h xs slots depth).raw.length ≤ (Training.raw (first h xs slots depth).tokens).length := by
  let ts := (first h xs slots depth).tokens
  have ok : Expands limits h ts xs := Task.valid _ (first h xs slots depth).here
  change (Describe.raw coder ts).length ≤ (Training.raw ts).length
  rw [← Describe.same_size ok,Describe.size _ ok,Describe.size _ ok]
  have le : (coder.encode (Training.train ts)).length ≤ (Describe.standard.encode (Training.train ts)).length :=
    (Describe.Refit.bracket false 8 (Training.counts ts) (Training.legal ts)).2
  omega

def State.pick (initial s : State t) :=
  if (s.score+7)/8 < min (Packed.bytesFor initial.tokens) (Training.storeSize xs.length) then s.raw
  else Training.fallback xs initial.tokens

theorem State.selection (initial s : State t) :
    Stream .complete 32768 h xs (initial.pick s) ∧
    (initial.pick s).length = min s.raw.length
      (min (Packed.block 64 initial.tokens).length (store xs).length) := by
  have ok := t.valid initial.here
  obtain ⟨safe,len⟩ := Training.fallback_spec ok
  obtain ⟨valid,size⟩ := s.correct
  have fixed : (Packed.block 64 initial.tokens).length = Packed.bytesFor initial.tokens := Packed.size 64 (fixed_ready ok)
  have plain : (store xs).length = Training.storeSize xs.length := store_size _
  rw [pick,← size,← fixed,← plain]
  split
  · exact ⟨valid,by omega⟩
  · exact ⟨safe,by omega⟩

def output (t : Task h xs) (s : State t) (actions : List Policy) :=
  s.pick (search coder t s actions)

def compress (slots depth : Nat) (actions : List Policy) (h xs : Bytes) :=
  let t := indexed h xs slots depth
  let s := t.start (Graph.order limits _ slots depth) coder
  output t s actions

def raw (slots depth : Nat) (actions : List Policy) (h xs : Bytes) :=
  let t := indexed h xs slots depth
  let s := t.start (Graph.order limits _ slots depth) coder
  (search coder t s actions).raw

theorem valid (slots depth : Nat) (actions : List Policy) (h xs : Bytes) :
    Stream .complete 32768 h xs (compress slots depth actions h xs) :=
  (State.selection _ _).1

theorem improves (slots depth : Nat) (actions : List Policy) (h xs : Bytes) :
    (compress slots depth actions h xs).length ≤
      (Training.compress (Training.shortest slots depth) h xs).length := by
  let t := indexed h xs slots depth
  let s := first h xs slots depth
  let u := search coder t s actions
  have ok := t.valid s.here
  have le := search_bound coder s actions
  have start : s.raw.length ≤ (Training.raw s.tokens).length := first_size ..
  have low : u.raw.length ≤ s.raw.length := by
    rw [u.correct.2,s.correct.2]
    exact Nat.div_le_div_right (Nat.add_le_add_right le _)
  change (s.pick u).length ≤ (Training.pick xs s.tokens).length
  rw [(s.selection u).2,(Training.pick_spec ok).2]
  omega

def gzip (slots depth : Nat) (actions : List Policy) (xs : Bytes) :=
  Gzip.wrap {} xs (compress slots depth actions [] xs)

def zlib (slots depth : Nat) (actions : List Policy) (preset : Option Bytes) (xs : Bytes) :=
  Zlib.wrap preset 2 xs (compress slots depth actions (preset.getD []) xs)

theorem inflate_ok (slots depth : Nat) (actions : List Policy) (bound : xs.length ≤ k) :
    inflate k (compress slots depth actions [] xs) = some xs :=
  inflate_iff.mpr ⟨bound,valid ..⟩

theorem gzip_ok (slots depth : Nat) (actions : List Policy) (bound : xs.length ≤ k) :
    Gzip.decode k (gzip slots depth actions xs) = some xs :=
  Gzip.decode_iff.mpr ⟨bound,(Gzip.wrap_spec Gzip.default_valid (valid ..)).file⟩

theorem zlib_ok (slots depth : Nat) (actions : List Policy) (preset : Option Bytes)
    (bound : xs.length ≤ k) :
    Zlib.decode preset k (zlib slots depth actions preset xs) = some xs :=
  Zlib.decode_iff.mpr ⟨bound,Zlib.wrap_valid _ (valid ..)⟩

end RCompress.Deflate.Reprice
