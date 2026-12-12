import RCompress.Cost.SharedPair

namespace RCompress.Shared.Fused
open Wire Brotli Uniform Shared.One Split

def portable (dict : LZ.Buffer) (d n : Nat) :=
  if d = 1 then Tile.shortest (byteAt dict 1) n
  else if n ≤ d then One.emit n d n
  else if n = d+1 then withByte dict d
  else emit (pick d (n-d)) d (n-d)

variable {d n r : Nat}

theorem portable_spec (ctx : ContextTables) (src : Sources)
    (pos : 0 < d) (inside : d ≤ src.lz.size) (cap : d ≤ 16777200)
    (lo : 2 ≤ n) (hi : n ≤ 16777216) :
    Stream ctx src true (portable src.lz d n) (LZ.periodic src.lz.toList d n) := by
  rw [portable]
  split
  next one =>
    subst d
    rw [one_period]
    exact (Tile.shortest_candidate ctx src _ _ (by omega) hi).extension
  split
  · exact periodic_stream ctx src pos inside (by omega) lo hi
  split
  next last => subst n;exact byte_spec ctx src (by omega) inside cap
  next =>
    have stream := spec ctx src (by omega) inside cap (show 2 ≤ n-d by omega) (by omega)
      (legal d (n-d))
    rwa [Nat.add_sub_cancel' (by omega : d ≤ n)] at stream

theorem roundtrip (s : Standard) {f : File} {large : Bool} (ok : f.Valid large)
    (pos : 0 < d) (inside : d ≤ f.lz.length) (cap : d ≤ 16777200)
    (lo : 2 ≤ n) (hi : n ≤ 16777216) :
    Shared.decompress s large f.put n (portable f.lz.toArray d n) =
      some (LZ.periodic f.lz d n) := by
  rw [via_file _ ok]
  have proof := portable_spec s.context (f.compile s) pos
    (by simpa [File.compile] using inside) cap lo hi
  exact decode_iff.mpr ⟨by simp,by simpa [File.compile] using proof⟩

theorem window_size (d : Nat) : (win d).wire.length ≤ 4 := by
  unfold win;split <;> decide

theorem nibble (n : Nat) : extra n ≤ 2 := by unfold extra;grind

theorem tail_bound (lo : 2 ≤ n) (hi : n ≤ 16777216) : (tailOf (q n)).length ≤ 24 := by
  obtain ⟨cell,idx,_⟩ := Band.locate copies_ok lo (by omega)
  have all : copies.all (fun x => decide (x.width ≤ 24)) = true := by decide +kernel
  have empty : Band.tailBits inserts 0 = [] := rfl
  simp only [tailOf,q,empty,List.nil_append]
  rw [Band.tailBits,low_length,Band.selected_at idx]
  exact of_decide_eq_true (List.all_eq_true.mp all _ (List.mem_of_getElem? idx))

theorem nibble_sum (d r : Nat) : extra (d+r) ≤ extra d + extra r + 1 := by
  unfold extra
  grind

theorem one_size (last : Bool) (d r : Nat) :
    (single last d r).length = 69 + 4*extra r + (tailOf (q r)).length + p.bits (tag d) := by
  have length : (headerBits last r).length = 20 + 4*extra r := by
    cases last <;> simp [headerBits,finalHeader] <;> omega
  simp only [single,coded,entry,payload,List.length_append,length,triple_length,
    Bool.toNat_false,low_length]
  omega

theorem combined_size (d r : Nat) :
    ((win d).wire ++ together d r).length = fixed d r + p.bits (tag d) := by
  have length : (headerBits true (d+r)).length = 20 + 4*extra (d+r) := by
    simp [headerBits,finalHeader];omega
  simp only [together,coded,entry,payload,List.length_append,length,triple_length,
    Bool.toNat_false,low_length,fixed]
  omega

theorem gain_apart (x : 2 ≤ d) (y : 2 ≤ r) (hi : d+r ≤ 16777216) :
    (raw (pick d r) d r).length + 53 ≤ ((win d).wire ++ apart d r).length := by
  have en : Mode.explicitTag.enabled r := .inl (by decide)
  have cmp := bit_optimal x y hi en
  rw [exact_size x y hi en] at cmp
  simp only [fixed,cost] at cmp
  rw [List.length_append,apart,List.length_append,one_size,one_size]
  have := nibble_sum d r
  by_cases same : sameTag d r <;> simp only [same,↓reduceIte] at cmp <;> omega

theorem gain_bytes (x : 2 ≤ d) (y : 2 ≤ r) (hi : d+r ≤ 16777216) :
    (emit (pick d r) d r).length + 6 ≤ (pack ((win d).wire ++ apart d r)).length := by
  rw [emit,pack_length,pack_length]
  have := gain_apart x y hi
  omega

theorem pair_le (x : 2 ≤ d) (y : 2 ≤ r) (hi : d+r ≤ 16777216) :
    (emit (pick d r) d r).length ≤ (packPair d r).length := by
  rw [packPair,pair]
  split
  next same =>
    have en : Mode.explicitTag.enabled r := .inl (by decide)
    have cmp := bit_optimal x y hi en
    rw [exact_size x y hi en] at cmp
    simp only [cost,same,↓reduceIte] at cmp
    rw [emit,pack_length,pack_length,combined_size]
    omega
  next => exact Nat.le_trans (Nat.le_add_right _ 6) (gain_bytes x y hi)

theorem pair_bound (x : 2 ≤ d) (y : 2 ≤ r) (hi : d+r ≤ 16777216) :
    (emit (pick d r) d r).length ≤ 22 := by
  have en : Mode.cacheTag.enabled r := .inl (by decide)
  have fee := minimum en d
  have small : cost Mode.cacheTag d r ≤ 20 := by rw [cost];split <;> decide
  have := nibble (d+r)
  have := tail_bound x (by omega)
  have := tail_bound y (by omega)
  have := window_size d
  have : p.bits (tag d) ≤ 24 := p.bit_limit (ordinary (by omega) (by omega))
  rw [emit,pack_length,exact_size x y hi (legal ..),fixed]
  omega

theorem one_more (dict : LZ.Buffer) (x : 2 ≤ d) (cap : d ≤ 16777200) :
    (withByte dict d).length ≤ 21 := by
  have := window_size d
  have := tail_bound x (by omega)
  have := nibble d
  have : p.bits (tag d) ≤ 24 := p.bit_limit (ordinary (by omega) (by omega))
  rw [withByte,pack_length,List.length_append,List.length_append,one_size,rawBlocks]
  simp only [List.cons_ne_nil,↓reduceIte,List.take_succ_cons,List.take_nil,List.drop_succ_cons,
    List.drop_nil,rawBlock,List.length_append,raw_length,List.length_replicate,unpack_length,
    List.length_cons,List.length_nil]
  rw [rawBlocks]
  simp [stop,padding]
  omega

theorem bounds (dict : LZ.Buffer) (pos : 0 < d) (cap : d ≤ 16777200)
    (lo : 2 ≤ n) (hi : n ≤ 16777216) :
    (portable dict d n).length ≤ 22 ∧ (portable dict d n).length ≤ (Split.encode dict d n).length := by
  rw [portable,Split.encode]
  split
  · have := Tile.no_longer (byteAt dict 1) n
    have := fill_bound (byteAt dict 1) hi
    omega
  split
  · have := small_wire pos (by omega) lo hi n
    omega
  split
  · have := one_more dict (by omega) cap
    omega
  · exact ⟨pair_bound (by omega) (by omega) (by omega),pair_le (by omega) (by omega) (by omega)⟩

end RCompress.Shared.Fused
