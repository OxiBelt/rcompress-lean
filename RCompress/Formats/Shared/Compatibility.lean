import RCompress.Formats.Shared.Split
import RCompress.Algorithms.TileSearch

namespace RCompress.Brotli
open Wire

theorem window_extends {w : Window} {bs : Bits} (ok : (window false).accepts w bs) :
    (window true).accepts w bs := by
  obtain ⟨first,a,b,one,two,rfl⟩ := ok
  refine ⟨_,_,_,one,?_,rfl⟩
  cases first with
  | false => exact two
  | true =>
    obtain ⟨p,c,d,left,right,rfl⟩ := two
    refine ⟨_,_,_,left,?_,rfl⟩
    by_cases hit : p ≠ 0
    · simp only [ne_eq,hit,↓reduceIte] at right ⊢
      exact right
    simp only [ne_eq,hit,↓reduceIte] at right ⊢
    obtain ⟨s,u,v,top,more,rfl⟩ := right
    refine ⟨_,_,_,top,?_,rfl⟩
    by_cases zero : s = 0
    · simp only [zero,↓reduceIte] at more ⊢
      exact more
    by_cases other : s ≠ 1
    · simp only [zero,ite_eq_left other,↓reduceIte] at more ⊢
      exact more
    simp only [zero,other,Bool.false_eq_true,↓reduceIte] at more
    contradiction

theorem Stream.extension {ctx src xs out} (spec : Stream ctx src false xs out) :
    Stream ctx src true xs out := by
  obtain ⟨w,a,b,h,head,seq,eq,wire⟩ := spec
  exact ⟨_,_,_,_,window_extends head,seq,eq,wire⟩

end RCompress.Brotli

namespace RCompress.Shared.Split
open Wire Brotli

def byteAt (dict : LZ.Buffer) (d : Nat) := dict[dict.size-d]?.getD 0

def withByte (dict : LZ.Buffer) (d : Nat) :=
  let start := (win d).wire
  let head := single false d d
  pack (start ++ (head ++ rawBlocks (start.length+head.length) [byteAt dict d]))

theorem byte_eq (dict : LZ.Buffer) {d : Nat} (pos : 0 < d) (inside : d ≤ dict.size) :
    seed dict d ++ [byteAt dict d] = LZ.periodic dict.toList d (d+1) := by
  rw [← grown dict pos inside]
  have ne : 0 < (seed dict d).length := by rw [seed_size inside];exact pos
  simp only [grow,seeded,List.toList_toArray,LZ.periodic,List.range_one,List.map_cons,
    List.map_nil,LZ.lane,LZ.origin,seed_size inside,Nat.sub_self,Nat.zero_mod,Nat.zero_add]
  simp [seed,dictionaryHead,byteAt,pos]

theorem byte_spec (ctx : ContextTables) (src : Sources) {d : Nat} (lo : 2 ≤ d)
    (inside : d ≤ src.lz.size) (cap : d ≤ 16777200) :
    Stream ctx src true (withByte src.lz d) (LZ.periodic src.lz.toList d (d+1)) := by
  let e := environment ctx src (win d)
  have first := init e lo inside (by omega)
  refine ⟨_,_,_,_,wb d,.more (first.block (regular d) false _)
    (raw_blocks_valid _ _ _ [byteAt src.lz d]),?_,unpack_pack _⟩
  rw [History.put_list,← byte_eq _ (by omega) inside]
  simp [seeded,e,environment]

theorem one_period (dict : LZ.Buffer) (n : Nat) :
    LZ.periodic dict.toList 1 n = List.replicate n (byteAt dict 1) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_replicate]
  split
  next lt => rw [LZ.periodic_read lt];simp [LZ.lane,LZ.origin,byteAt,Nat.mod_one]
  next ge => exact List.getElem?_eq_none (by rw [LZ.periodic_length];omega)

/-- Bypass a one-byte seed. An unmatched last byte is stored separately
    so the previous command always ends before the dictionary boundary
    or exactly at it. -/
def encode (dict : LZ.Buffer) (d n : Nat) :=
  if d = 1 then Uniform.Tile.shortest (byteAt dict 1) n
  else if n ≤ d then One.emit n d n
  else if n = d+1 then withByte dict d
  else packPair d (n-d)

theorem encode_spec (ctx : ContextTables) (src : Sources) {d n : Nat} (pos : 0 < d)
    (inside : d ≤ src.lz.size) (cap : d ≤ 16777200) (lo : 2 ≤ n) (hi : n ≤ 16777216) :
    Stream ctx src true (encode src.lz d n) (LZ.periodic src.lz.toList d n) := by
  rw [encode]
  split
  next one =>
    subst d
    rw [one_period]
    exact (Uniform.Tile.shortest_candidate ctx src _ _ (by omega) hi).extension
  split
  · exact One.periodic_stream ctx src pos inside (by omega) lo hi
  split
  next last => subst n;exact byte_spec ctx src (by omega) inside cap
  next =>
    have stream := pair_spec ctx src (by omega) inside cap (show 2 ≤ n-d by omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega : d ≤ n)] at stream

theorem roundtrip (s : Standard) {f : File} {large : Bool} (ok : f.Valid large)
    {d n : Nat} (pos : 0 < d) (inside : d ≤ f.lz.length) (cap : d ≤ 16777200)
    (lo : 2 ≤ n) (hi : n ≤ 16777216) :
    Shared.decompress s large f.put n (encode f.lz.toArray d n) = some (LZ.periodic f.lz d n) := by
  rw [via_file _ ok]
  have proof := encode_spec s.context (f.compile s) pos
    (by simpa [File.compile] using inside) cap lo hi
  exact decode_iff.mpr ⟨by simp,by simpa [File.compile] using proof⟩

end RCompress.Shared.Split
