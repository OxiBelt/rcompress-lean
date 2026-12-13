import RCompress.Formats.Deflate.BlockGraph

namespace RCompress.Deflate.Split
open LZ

structure Pair (h xs : Bytes) where
  fixed : List Token
  other : Piece
  expands : Expands limits h fixed xs
  valid : Valid h xs other

abbrev Builder := (h xs : Bytes) → Pair h xs

variable {h xs : Bytes} {t : Reprice.Task h xs}

def choices (xs : Bytes) (both : Pair h xs) :=
  let encoded := [Piece.fixed both.fixed,both.other]
  if xs.length ≤ 65535 then Piece.plain xs :: encoded else encoded

theorem both_present (pair : Pair h xs) :
    Piece.fixed pair.fixed ∈ choices xs pair ∧ pair.other ∈ choices xs pair := by
  rw [choices];split <;> simp

def family (make : Builder) : Factory where
  options h xs := choices xs (make h xs)
  nonempty _ _ := List.ne_nil_of_mem (both_present _).1
  cap := 3
  bound _ _ := by rw [choices];split <;> simp
  ok h xs p mem := by
    rw [choices] at mem
    split at mem
    next small =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact ⟨rfl,small⟩
      · exact (make h xs).expands
      · exact (make h xs).valid
    next =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · exact (make h xs).expands
      · exact (make h xs).valid

def once (src : Training.Source) (c : Describe.Coder) : Builder :=
  fun h xs =>
    let ts := src.tokens h xs
    let b := Training.train ts
    let ok := src.valid h xs
    ⟨ts,.dynamic b (c.encode b) ts,ok,
      ok,c.ok b (Training.counts _) (Training.legal _),Training.trained ok⟩

def pair (t : Reprice.Task h xs) (u v : Reprice.State t) : Pair h xs :=
  ⟨u.tokens,.dynamic v.book v.header v.tokens,t.valid u.here,t.valid v.here,v.complete,v.ready⟩

def learned (slots depth : Nat) (actions : List Reprice.Policy) : Builder :=
  fun h xs =>
    let task := Reprice.indexed h xs slots depth
    have sorted : task.graph.Ordered := Graph.order limits _ slots depth
    let seed := task.start sorted Reprice.coder
    pair task seed (Reprice.Method.guided.run task sorted seed actions)

def pick (xs : Bytes) (x : Cut.Label Piece) :=
  if (x.cost+7)/8 < Training.storeSize xs.length then wire x else store xs

def compress (make : Builder) (width span : Nat) (h xs : Bytes) :=
  let a := Cut.grid width h xs
  pick xs (plan (family make) a span)

theorem choice (make : Builder) (width span : Nat) (h xs : Bytes) :
    Stream .complete 32768 h xs (compress make width span h xs) ∧
    (compress make width span h xs).length =
      min ((encode (family make) width span h xs).length) (store xs).length := by
  obtain ⟨safe,eq⟩ := encoded (family make) width span h xs
  have size : (store xs).length = Training.storeSize xs.length := store_size _
  unfold encode at safe eq ⊢
  rw [compress,pick,← eq,← size]
  split
  · exact ⟨safe,Nat.min_eq_left (by omega) |>.symm⟩
  · exact ⟨store_valid ..,by omega⟩

theorem one (make : Builder) (width span : Nat) (h xs : Bytes) {p : Piece}
    (mem : p ∈ choices xs (make (retain 32768 h) xs)) :
    (compress make width span h xs).length ≤ (advance p 0+7)/8 := by
  have le := direct (family make) width span h xs (p := p) mem
  rw [(choice ..).2,(encoded ..).2]
  exact Nat.le_trans (Nat.min_le_left ..) (Nat.div_le_div_right (Nat.add_le_add_right le 7))

theorem no_regression (slots depth width span : Nat) (actions : List Reprice.Policy)
    (h xs : Bytes) :
    (compress (learned slots depth actions) width span h xs).length ≤
      (Reprice.compress slots depth actions (retain 32768 h) xs).length := by
  let history := retain 32768 h
  let task := Reprice.indexed history xs slots depth
  let seed := Reprice.first history xs slots depth
  let next := Reprice.search Reprice.coder task seed actions
  let make := learned slots depth actions
  have same : make history xs = pair task seed next := by
    exact congrArg (pair task seed) (Reprice.Method.guided.run_eq task
      (Graph.order limits _ slots depth) seed actions)
  obtain ⟨x,y⟩ := both_present (make history xs)
  rw [same] at x y
  have first := one make width span h xs (p := .fixed seed.tokens) (by
    change _ ∈ choices xs (make history xs);rw [same];exact x)
  have second := one make width span h xs (p := .dynamic next.book next.header next.tokens) (by
    change _ ∈ choices xs (make history xs);rw [same];exact y)
  change (compress make width span h xs).length ≤ (seed.pick next).length
  rw [(seed.selection next).2,next.correct.2]
  have plain := (choice make width span h xs).2
  change (compress make width span h xs).length ≤ (0+next.score+7)/8 at second
  rw [advance,Reprice.count_sum] at first
  have fixed : (Packed.block 64 seed.tokens).length = (fixedBits seed.tokens+7)/8 :=
    Shortest.write_size (Shortest.fast history xs slots depth)
  rw [fixed,Shortest.total]
  rw [Nat.zero_add] at second
  rw [Nat.zero_add,Nat.add_comm 10] at first
  exact Nat.le_min.mpr ⟨second,Nat.le_min.mpr ⟨first,Nat.le_trans (Nat.le_of_eq plain) (Nat.min_le_right ..)⟩⟩

def gzip (m : Builder) (width span : Nat) (xs : Bytes) :=
  Gzip.wrap {} xs (compress m width span [] xs)

def zlib (m : Builder) (width span : Nat) (preset : Option Bytes) (xs : Bytes) :=
  Zlib.wrap preset 2 xs (compress m width span (preset.getD []) xs)

theorem roundtrip (m : Builder) (width span : Nat) {k : Nat} (le : xs.length ≤ k) :
    inflate k (compress m width span [] xs) = some xs :=
  inflate_iff.mpr ⟨le,(choice ..).1⟩

theorem gzip_ok (m : Builder) (width span : Nat) {k : Nat} (le : xs.length ≤ k) :
    Gzip.decode k (gzip m width span xs) = some xs :=
  Gzip.decode_iff.mpr ⟨le,(Gzip.wrap_spec Gzip.default_valid (choice ..).1).file⟩

theorem zlib_ok (m : Builder) (width span : Nat) (preset : Option Bytes)
    {k : Nat} (le : xs.length ≤ k) : Zlib.decode preset k (zlib m width span preset xs) = some xs :=
  Zlib.decode_iff.mpr ⟨le,Zlib.wrap_valid _ (choice ..).1⟩

end RCompress.Deflate.Split
