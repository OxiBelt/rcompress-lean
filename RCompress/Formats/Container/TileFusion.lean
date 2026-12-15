import RCompress.Formats.Container.TileScanner

namespace RCompress.Container.Tiles.Fusion

open RCompress.Container.Tiles.Codec

def compact (z : Register.Live) : Key := ⟨z.extent,z.value.toNat⟩

def encode (c : Convention) (xs : Bytes) :=
  if xs.length ≤ 112 then
    (Scanner.run c Register.take Register.start xs).map compact
  else none

def decode (c : Convention) (r : Key) :=
  if r.id < 2^64 then
    (Register.unpack r.extent (BitVec.ofNat 64 r.id)).map (initial c)
  else none

theorem fold {ts : Word} (le : span ts ≤ 103) :
    (Register.save ts).map compact = some (index ts) := by
  have ok : Register.save ts = some (Register.expected ts.reverse) := by
    rw [Register.fits,ite_eq_left le]
  obtain ⟨len,_,id,_⟩ := Register.output ok
  rw [ok,Option.map_some,compact,len,id,index,(Snapshot.saved ts).1]

theorem writer (c : Convention) (xs : Bytes) :
    encode c xs = if xs.length ≤ 112 then Codec.encode c xs else none := by
  rw [encode,Scanner.result,Codec.encode]
  split
  next size =>
    cases h : reference c xs with
    | none => rfl
    | some ts =>
      have len := equal_length c ts
      rw [(language ..).mp h] at len
      exact fold (by omega)
  next => rfl

theorem reader (c : Convention) (r : Key) :
    decode c r = if r.extent ≤ 103 then Codec.decode c r else none := by
  rw [decode]
  by_cases live : r.extent ≤ 103
  · rw [ite_eq_left live]
    split
    next ok =>
      rw [Register.refinement live,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ok]
      rfl
    next no =>
      have h := Register.bound live
      exact ((Codec.rejects ..).mpr (by omega)).symm
  · rw [ite_eq_right live]
    split
    · rw [(Register.rejected ..).mpr (.inl (by omega))];rfl
    · rfl

end RCompress.Container.Tiles.Fusion

namespace RCompress.Container.Tiles.Fusion
open RCompress.Container.Tiles.Codec

variable {xs : Bytes} {c : Convention} {r : Key}

theorem written (ok : encode c xs = some r) :
    Codec.encode c xs = some r ∧ r.extent ≤ 103 ∧ r.id < 2^64 := by
  rw [writer] at ok
  split at ok
  next size =>
    obtain ⟨len,low⟩ := Codec.stored ok
    have small : r.extent ≤ 103 := by omega
    exact ⟨ok,small,Nat.lt_trans low (Register.bound small)⟩
  next => contradiction

theorem restore (ok : encode c xs = some r) : decode c r = some xs := by
  obtain ⟨ref,small,_⟩ := written ok
  rw [reader,ite_eq_left small,Codec.roundtrip ref]

theorem canonical (ok : decode c r = some xs) : encode c xs = some r := by
  rw [reader] at ok
  split at ok
  next le =>
    have ref := Codec.canonical ok
    obtain ⟨len,_⟩ := Codec.stored ref
    rw [writer,ite_eq_left (by omega),ref]
  next => contradiction

theorem allKeys : (decode c r).isSome = true ↔ r.extent ≤ 103 ∧ r.id < count r.extent := by
  rw [reader]
  have rejects := Codec.rejects c r
  cases h : Codec.decode c r <;> simp [h] at rejects ⊢ <;> omega

theorem continuation (p : Policy) (s : Brotli.Standard)
    (ok : encode p.profile.convention xs = some r) (tail : Bytes) :
    ((decode p.profile.convention r).map
      (fun bs => Gaps.Accept p s bs tail)).getD false = Gaps.Accept p s xs tail := by
  rw [restore ok];rfl

end RCompress.Container.Tiles.Fusion
