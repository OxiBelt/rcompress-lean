import RCompress.Algorithms.TileGaps

namespace RCompress.Brotli.Uniform
open Wire

def Tile.ofTag (tag : Nat) : Tile := ⟨insertIndex tag,copyIndex tag + 2⟩

theorem Tile.ofTag_cmd {t : Tile} (ok : t.Valid) : Tile.ofTag (tagOf t.cmd) = t := by
  have all : Tile.menu.all (fun a => decide (Tile.ofTag (tagOf a.cmd) = a)) = true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all _ (Tile.menu_iff.mpr ok))

structure Guess where
  byte : UInt8
  len : Nat
  tag : Nat
  deriving BEq, Repr

/-- Extract three speculative fields without building any Huffman books.
    This does not validate a stream. -/
def guess (xs : Bytes) : Option Guess := do
  let (hd,r) ← header.run ((unpack xs).drop 1)
  let (literal,a) ← readLow 8 (r.drop 17)
  let (tag,_) ← readLow 10 (a.drop 4)
  return ⟨UInt8.ofNat literal,hd.size,tag⟩

theorem literal_skip (dir : Bool) (b : UInt8) (r : Bits) :
    (controls dir ++ (leaf 256 b.toNat ++ r)).drop 17 = low 8 b.toNat ++ r := by
  have eq : leaf 256 b.toNat = low 2 1 ++ (low 2 0 ++ low 8 b.toNat) := by
    simp [leaf,simpleBits,putFields,show alphabetBits 256 = 8 by rfl]
  rw [eq]
  change (controls dir ++ ((low 2 1 ++ (low 2 0 ++ low 8 b.toNat)) ++ r)).drop 17 = _
  rw [List.append_assoc,List.append_assoc]
  rfl

theorem command_skip (tag : Nat) (r : Bits) :
    (leaf 704 tag ++ r).drop 4 = low 10 tag ++ r := by
  have eq : leaf 704 tag = low 2 1 ++ (low 2 0 ++ low 10 tag) := by
    simp [leaf,simpleBits,putFields,show alphabetBits 704 = 10 by rfl]
  rw [eq,List.append_assoc,List.append_assoc]
  rfl

variable {b : UInt8} {n k : Nat} {q : Command} {t : Tile} {xs : Bytes}

theorem guess_write (dir : Bool) (d : Nat) (data : Bits)
    (ok : q.Valid) (lo : 0 < n) (hi : n ≤ 16777216) :
    guess (write dir b n q d data) = some ⟨b,n,tagOf q⟩ := by
  have fit : tagOf q < 2^10 := by have := (command_roundtrip ok []).1;omega
  rw [guess,write,unpack_pack,align,List.cons_append,List.drop_succ_cons,List.drop_zero,
    List.append_assoc,Grammar.run_append _ (final_ok lo hi)]
  simp only [Option.bind_eq_bind,Option.bind_some,triple,List.append_assoc,literal_skip,
    readLow_emit b.toNat_lt,command_skip,readLow_emit fit,UInt8.ofNat_toNat,Option.pure_def]
  rfl

def certifies (xs : Bytes) (g : Guess) : Bool :=
  let a := Tile.ofTag g.tag
  (decide (a.feasible g.len) && xs == a.emit g.byte g.len) ||
    xs == fill g.byte g.len

def probe (xs : Bytes) : Option (UInt8 × Nat) := do
  if (xs.drop 13).isEmpty then
    let g ← guess xs
    if 0 < g.len ∧ g.len ≤ 16777216 ∧ certifies xs g then
      some (g.byte,g.len)
    else none
  else none

def Family (xs : Bytes) (b : UInt8) (n : Nat) :=
  0 < n ∧ n ≤ 16777216 ∧
    ((∃ a : Tile, a.feasible n ∧ xs = a.emit b n) ∨ xs = fill b n)

theorem probe_iff : probe xs = some (b,n) ↔ Family xs b n := by
  constructor
  · unfold probe
    intro got
    split at got
    next =>
      obtain ⟨g,_,test⟩ := Option.bind_eq_some_iff.mp got
      split at test
      next gate =>
        cases test
        obtain ⟨lo,hi,cert⟩ := gate
        refine ⟨lo,hi,?_⟩
        simp only [certifies,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at cert
        exact cert.imp_left fun h => ⟨_,h⟩
      next => contradiction
    next => contradiction
  · rintro ⟨lo,hi,alt⟩
    have short : xs.length ≤ 13 := by
      rcases alt with ⟨a,_,rfl⟩ | rfl
      · rw [Tile.emit_size];split <;> decide
      · exact (fill_bound b hi).2
    have skip : xs.drop 13 = [] := List.drop_eq_nil_of_le short
    rw [probe,skip]
    rcases alt with ⟨a,ok,rfl⟩ | rfl
    · have read := guess_write (b := b) true 16 [] (Tile.cmd_valid ok.1) lo hi
      simp [Tile.emit,read,lo,hi,certifies,Tile.ofTag_cmd ok.1,ok]
    · have val : (fillCommand n).Valid := by simp [Command.Valid,fillCommand];omega
      have read := guess_write (b := b) false 0 (tailOf (fillCommand n)) val lo hi
      simp [fill,read,lo,hi,certifies]

theorem Family.valid (f : Family xs b n) (ctx : ContextTables) (src : Sources) :
    Stream ctx src false xs (List.replicate n b) := by
  rcases f with ⟨lo,hi,⟨t,ok,rfl⟩ | rfl⟩
  · exact Tile.emit_spec ok.1 ok.2 _ _ _ lo hi
  · exact fill_spec _ _ _ lo hi

theorem probe_shortest (b : UInt8) (lo : 0 < n) (hi : n ≤ 16777216) :
    probe (Tile.shortest b n) = some (b,n) := by
  apply probe_iff.mpr
  refine ⟨lo,hi,?_⟩
  unfold Tile.shortest
  split
  next h => exact .inl ⟨_,(Tile.best_optimal h).1,rfl⟩
  next => exact .inr rfl

def fast (s : Standard) (k : Nat) (xs : Bytes) : Option Bytes :=
  match probe xs with
  | some (x,n) => if n ≤ k then some (List.replicate n x) else none
  | none => decompress s k xs

theorem fast_eq (s : Standard) (k : Nat) (xs : Bytes) : fast s k xs = decompress s k xs := by
  rw [fast]
  split
  next x n result =>
    have spec := (probe_iff.mp result).valid s.context (ordinary s)
    split
    next le => exact (decode_iff.mpr ⟨by simpa using le,spec⟩).symm
    next large =>
      cases eq : decompress s k xs with
      | none => rfl
      | some out =>
        obtain ⟨len,valid⟩ := decode_iff.mp eq
        have one : decompress s n xs = some (List.replicate n x) :=
          decode_iff.mpr ⟨by simp,spec⟩
        have two : decompress s n xs = some out :=
          decode_iff.mpr ⟨by omega,valid⟩
        rw [← Option.some.inj (one.symm.trans two),List.length_replicate] at len
        exact False.elim (large len)
  next => rfl

end RCompress.Brotli.Uniform
