import RCompress.Formats.Container.TileBudget

namespace RCompress.Container.Tiles.Codec

def classify (v : Chunk) : Option Tile :=
  if v.value = piece none then some none
  else if v.value = piece (some false) then some (some false)
  else if v.value = piece (some true) then some (some true)
  else none

theorem classified (t : Tile) : classify (Chunk.make (piece t)) = some t := by
  rcases t with _|(_|_) <;> decide +kernel

theorem classify_all (ts : Word) :
    ((ts.map piece).map Chunk.make).mapM classify = some ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons,List.map_cons,List.mapM_cons,classified,ih];rfl

/-- Recognize the exact canonical image, including the prefix, by parsing all chunks. -/
def reference (c : Convention) (xs : Bytes) : Option Word := do
  let f ← Frame.parse xs
  let ts ← f.chunks.tail.mapM classify
  if initial c ts = xs then some ts else none

theorem frame (c : Convention) (ts : Word) :
    Frame.parse (initial c ts) = some ⟨c.encode true,(source ts).map Chunk.make⟩ := by
  apply Frame.roundtrip (by cases c <;> decide)
  intro v mem
  exact (defined ts).1 v (by simpa [Trailing.after,split] using mem)

theorem written (c : Convention) (ts : Word) :
    reference c (initial c ts) = some ts := by
  rw [reference,frame]
  simp only [source,List.map_cons,List.tail_cons,Option.bind_eq_bind,Option.bind_some,
    classify_all,↓reduceIte]

theorem language (c : Convention) (xs : Bytes) (ts : Word) :
    reference c xs = some ts ↔ initial c ts = xs := by
  constructor
  · intro hit
    unfold reference at hit
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,_,_,res⟩ := hit
    split at res
    next eq => cases res;exact eq
    next => contradiction
  · rintro rfl
    exact written c ts

end RCompress.Container.Tiles.Codec

namespace RCompress.Container.Tiles.Codec

structure Key where
  extent : Nat
  id : Nat
  deriving DecidableEq, Repr, BEq

def index (ts : Word) : Key :=
  let r := Snapshot.save ts
  ⟨r.size,r.id⟩

def encode (c : Convention) (xs : Bytes) := (reference c xs).map index

def decode (c : Convention) (x : Key) :=
  (Snapshot.load x.extent x.id).map (initial c)

theorem keeps (ts : Word) :
    (index ts).extent = span ts ∧ (index ts).id < count (span ts) := by
  obtain ⟨size,small,_⟩ := Snapshot.saved ts
  exact ⟨size,small⟩

theorem save (c : Convention) (ts : Word) :
    encode c (initial c ts) = some (index ts) := by rw [encode,written];rfl

theorem restore (c : Convention) (ts : Word) :
    decode c (index ts) = some (initial c ts) := by
  rw [decode,(keeps ts).1]
  simp only [index,Snapshot.direct,Option.map_some]

theorem roundtrip {c : Convention} {xs : Bytes} {r : Key} (ok : encode c xs = some r) :
    decode c r = some xs := by
  obtain ⟨ts,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [restore,(language ..).mp hit]

theorem canonical {c : Convention} {xs : Bytes} {r : Key} (ok : decode c r = some xs) :
    encode c xs = some r := by
  obtain ⟨ts,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
  have good : r.id < count r.extent := by
    apply Nat.lt_of_not_ge
    intro bad
    have no := Snapshot.rejects.mpr bad
    rw [hit] at no
    contradiction
  obtain ⟨ys,found,sz,ranked⟩ := Snapshot.onto good
  rw [Snapshot.reads,found] at hit
  cases hit
  rw [save,index]
  simp only [(Snapshot.saved ts).1,sz,ranked]

theorem rejects (c : Convention) (r : Key) :
    decode c r = none ↔ count r.extent ≤ r.id := by
  rw [decode,Option.map_eq_none_iff,Snapshot.rejects]

def decideTail (p : Policy) (s : Brotli.Standard) (r : Key) (tail : Bytes) :=
  match decode p.profile.convention r with
  | none => false
  | some xs => Gaps.Accept p s xs tail

theorem preservation (p : Policy) (s : Brotli.Standard) {xs : Bytes} {r : Key}
    (ok : encode p.profile.convention xs = some r) (tail : Bytes) :
    decideTail p s r tail = Gaps.Accept p s xs tail := by
  rw [decideTail,roundtrip ok]

end RCompress.Container.Tiles.Codec

namespace RCompress.Container.Tiles.Codec

theorem stored {c : Convention} {xs : Bytes} {r : Key} (ok : encode c xs = some r) :
    xs.length = 9+r.extent ∧ r.id < count r.extent := by
  obtain ⟨ts,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [← (language ..).mp hit,equal_length,(keeps ts).1]
  exact ⟨rfl,(keeps ts).2⟩

theorem bounded {c : Convention} {xs : Bytes} {r : Key} (ok : encode c xs = some r)
    (small : xs.length < 2^63) : r.id < 2^(Density.fast r.extent) := by
  obtain ⟨len,low⟩ := stored ok
  have cap : r.extent < 2^63 := by omega
  apply Nat.lt_of_lt_of_le low
  rw [Density.capacity,Density.formula cap]
  exact Nat.le_refl _

theorem separated (p : Policy) (s : Brotli.Standard) {ts us : Word}
    (ok : Room (span ts)) (size : span ts = span us) :
    decideTail p s (index ts) (Trailing.appendix (source us)) = true ↔ ts = us := by
  rw [preservation p s (save ..)]
  exact distinguishes p s ok size

theorem use_all {n i : Nat} (ok : i < count n) (c : Convention) :
    ∃ xs, xs.length = 9+n ∧ encode c xs = some ⟨n,i⟩ := by
  obtain ⟨ts,load,_,_⟩ := Snapshot.onto ok
  have dec : decode c ⟨n,i⟩ = some (initial c ts) := by
    simp only [decode,Snapshot.reads,load,Option.map_some]
  exact ⟨_,(stored (canonical dec)).1, canonical dec⟩

end RCompress.Container.Tiles.Codec
