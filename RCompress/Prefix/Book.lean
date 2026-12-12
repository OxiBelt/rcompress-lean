import RCompress.Prefix.Kraft
import RCompress.Prefix.Trie
import RCompress.Formats.Alphabet

namespace RCompress.PrefixCode
open Wire

def width (ws : List Nat) (s : Nat) := ws[s]?.getD 0

def word (o : Order) (ws : List Nat) (s : Nat) :=
  let n := width ws s
  high n (numeral o ws s n)

def entries (o : Order) (ws : List Nat) :=
  (List.range ws.length).filterMap fun s =>
    if 0 < width ws s then some (s,word o ws s) else none

variable {ws : List Nat} {o : Order} {s depth : Nat} {bs : Bits}

theorem width_pos (h : 0 < width ws s) : s < ws.length := by
  by_cases lt : s < ws.length
  · exact lt
  · simp [width,List.getElem?_eq_none (Nat.le_of_not_gt lt)] at h

theorem width_spec (h : 0 < width ws s) : Present ws s (width ws s) :=
  ⟨by simp [width,List.getElem?_eq_getElem (width_pos h)],h⟩

theorem word_shape (ok : Fits ws depth) :
    Shape o ws s bs ↔ 0 < width ws s ∧ bs = word o ws s := by
  constructor
  · rintro ⟨w,⟨hit,pos⟩,code⟩
    have eq := (prefix_iff.mp code).2
    simpa only [word,width,hit,Option.getD_some] using And.intro pos eq
  · rintro ⟨pos,rfl⟩
    exact ⟨_,width_spec pos,prefix_iff.mpr ⟨numeral_fits o ok (width_spec pos),rfl⟩⟩

theorem entries_correct (ok : Fits ws depth) :
    (s,bs) ∈ entries o ws ↔ Shape o ws s bs := by
  rw [word_shape ok, entries, List.mem_filterMap]
  constructor
  · rintro ⟨i,_,hit⟩
    split at hit
    next pos => cases hit; exact ⟨pos,rfl⟩
    next => contradiction
  · rintro ⟨pos,rfl⟩
    exact ⟨s,List.mem_range.mpr (width_pos pos),ite_eq_left pos⟩

theorem entries_free (ok : Fits ws depth) (o : Order) : Tree.Free (entries o ws) := by
  intro i a ha j b hb
  exact prefix_free ok ((entries_correct ok).mp ha) ((entries_correct ok).mp hb)

theorem canonical_exact (ok : Fits ws depth) (o : Order) :
    Exact (Tree.compile (entries o ws)).read (Shape o ws) := by
  intro xs x rest
  rw [Tree.compile_exact (entries_free ok o)]
  simp only [entries_correct ok]

def book (o : Order) (ws : List Nat) {depth : Nat} (ok : Fits ws depth) : Alphabet where
  shape := Shape o ws
  active s := 0 < width ws s
  word := word o ws
  parse := (Tree.compile (entries o ws)).read
  encoding := word_shape ok
  reading := canonical_exact ok o
  progress := fun h => by simpa [word] using h

theorem book_emit (o : Order) (ok : Fits ws depth) (pos : 0 < width ws s) (rest : Bits) :
    (book o ws ok).parse (word o ws s ++ rest) = some (s,rest) :=
  (book o ws ok).parse_word pos rest

theorem book_size (o : Order) (ws : List Nat) (s : Nat) :
    (word o ws s).length = width ws s := high_length ..

theorem book_progress (ok : Fits ws depth) {rest : Bits}
    (got : (book o ws ok).parse bs = some (s,rest)) :
    rest.length < bs.length ∧ bs.length ≤ rest.length + depth := by
  obtain ⟨pos,rfl⟩ := (book o ws ok).parse_iff.mp got
  change 0 < width ws s at pos
  have le := (width_spec pos).depth_le ok
  change rest.length < (word o ws s ++ rest).length ∧
    (word o ws s ++ rest).length ≤ rest.length + depth
  rw [List.length_append,book_size]
  omega

end RCompress.PrefixCode
