import RCompress.Formats.Container.TileAggregateWidth

namespace RCompress.Container.Tiles.Aggregate

def derived (n : Nat) (v : Window) :=
  if n < 3 then n else v.here+v.one+v.two+v.three/2

theorem shortcut (n : Nat) : derived n (Register.lag n) = offset n := by
  rcases n with _|⟨_|⟨_|k⟩⟩
  · rfl
  · rfl
  · rfl
  · rw [derived,ite_eq_right (by omega)]
    change count k + count (k+1) + count (k+2) + count (k+3)/2 = offset (k+3)
    have last := cost (k+3)
    have one := recurrence k
    have two := recurrence (k+1)
    have three := recurrence (k+2)
    simp only [Nat.add_assoc, Nat.reduceAdd] at last three two
    omega

open Register

abbrev Mixed := BitVec 65

def origin (n : Nat) (x : Counts) : Mixed :=
  if n < 3 then BitVec.ofNat 65 n else
    x.a.setWidth 65 + x.b.setWidth 65 + x.c.setWidth 65 + (x.d >>> 1).setWidth 65

theorem enlarged {i : Nat} (small : i ≤ 103) :
    (BitVec.ofNat 64 (count i)).setWidth 65 = BitVec.ofNat 65 (count i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (bound small),BitVec.toNat_ofNat]

theorem halve {i : Nat} (small : i ≤ 103) :
    ((BitVec.ofNat 64 (count i)) >>> 1).setWidth 65 = BitVec.ofNat 65 (count i/2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (bound small),Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]

theorem position {n : Nat} (ok : n ≤ 103) :
    origin n (pack (lag n)) = BitVec.ofNat 65 (offset n) := by
  rw [← shortcut,derived,origin]
  split
  · rfl
  next live =>
    obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
    change (BitVec.ofNat 64 (count k)).setWidth 65 +
      (BitVec.ofNat 64 (count (k+1))).setWidth 65 +
      (BitVec.ofNat 64 (count (k+2))).setWidth 65 +
      ((BitVec.ofNat 64 (count (k+3))) >>> 1).setWidth 65 =
      BitVec.ofNat 65 (count k+count (k+1)+count (k+2)+count (k+3)/2)
    rw [enlarged (by omega),enlarged (by omega),enlarged (by omega),halve ok]
    simp only [BitVec.ofNat_add]

end RCompress.Container.Tiles.Aggregate

namespace RCompress.Container.Tiles.Aggregate

def finish (z : Register.Live) : Mixed :=
  origin z.extent z.counts + z.value.setWidth 65

theorem exact_finish {ts : Word} {z : Register.Live} (ok : Register.save ts = some z) :
    (finish z).toNat = save ts := by
  obtain ⟨n,cap,id,_⟩ := Register.output ok
  have prep : z.counts = Register.pack (Register.lag z.extent) := by
    rw [Register.fits] at ok
    split at ok
    · cases ok;rfl
    · contradiction
  have size := (bounds ts).2
  unfold save at size
  have lim : offset (span ts+1) ≤ offset 104 := mono (by omega)
  have max : offset 104 < 2^65 := by decide +kernel
  rw [finish,prep,position cap,BitVec.toNat_add,BitVec.toNat_ofNat,
    BitVec.toNat_setWidth,n,id,save]
  omega

def encode (c : Convention) (xs : Bytes) : Option Mixed :=
  if xs.length ≤ 112 then
    (Scanner.run c Register.take Register.start xs).map finish
  else none

theorem image (c : Convention) (ts : Word) (le : span ts ≤ 103) :
    (encode c (initial c ts)).map BitVec.toNat = some (save ts) := by
  have hit : Register.save ts = some (Register.expected ts.reverse) := by
    rw [Register.fits,ite_eq_left le]
  rw [encode,equal_length,ite_eq_left (by omega),Scanner.intro_bytes]
  change ((Register.save ts).map finish).map BitVec.toNat = _
  rw [hit,Option.map_some,Option.map_some,exact_finish hit]

theorem source_of {c : Convention} {xs : Bytes} {v : Mixed} (ok : encode c xs = some v) :
    ∃ ts, initial c ts = xs ∧ span ts ≤ 103 ∧ save ts = v.toNat := by
  rw [encode,Scanner.result] at ok
  split at ok
  next size =>
    cases hit : Codec.reference c xs with
    | none => rw [hit] at ok;contradiction
    | some ts =>
      have eq := (Codec.language ..).mp hit
      have le := equal_length c ts
      rw [eq] at le
      have h := image c ts (by omega)
      rw [eq] at h
      have good : encode c xs = some v := by rw [encode,Scanner.result,ite_eq_left size];exact ok
      rw [good,Option.map_some] at h
      exact ⟨ts,eq,by omega,(Option.some.inj h).symm⟩
  next => contradiction

def restore (c : Convention) (v : Mixed) := (read 103 v.toNat).map (initial c)

theorem roundtrip {c : Convention} {xs : Bytes} {v : Mixed} (ok : encode c xs = some v) :
    restore c v = some xs := by
  obtain ⟨ts,rfl,le,eq⟩ := source_of ok
  rw [restore,← eq,inverse le,Option.map_some]

end RCompress.Container.Tiles.Aggregate

namespace RCompress.Container.Tiles.Aggregate

theorem canonical {c : Convention} {v : Mixed} {xs : Bytes} (ok : restore c v = some xs) :
    encode c xs = some v := by
  have small : v.toNat < offset (103+1) := by
    apply Nat.lt_of_not_ge
    intro no
    rw [restore,(rejects ..).mpr no] at ok
    contradiction
  obtain ⟨ts,hit,le,eq⟩ := onto small
  rw [restore,hit,Option.map_some] at ok
  cases ok
  have h := image c ts le
  obtain ⟨k,same,rank⟩ := Option.map_eq_some_iff.mp h
  rw [same,BitVec.eq_of_toNat_eq (rank.trans eq)]

theorem exact_limit (c : Convention) (v : Mixed) :
    restore c v = none ↔ 36451839895095363876 ≤ v.toNat := by
  rw [restore,Option.map_eq_none_iff,rejects]
  rfl

end RCompress.Container.Tiles.Aggregate
