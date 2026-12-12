import RCompress.Formats.Brotli.Store

/-! Preserve all bits of the verified writer while keeping the payload
    in octets. The first header includes WBITS. Each further header
    starts at the next octet, so each raw header occupies three bytes. -/

namespace RCompress.Brotli
open Wire

def putRaw (first : Bool) (xs : Bytes) : Bytes :=
  let start := if first then [false] else []
  if xs = [] then pack (start ++ stop)
  else
    let head := xs.take 65536
    pack (start ++ smallRaw head.length) ++ (head ++ putRaw false (xs.drop 65536))
termination_by xs.length
decreasing_by
  have : 0 < xs.length := List.length_pos_iff.mpr (by assumption)
  rw [List.length_drop]
  omega

theorem raw_length (n : Nat) : (smallRaw n).length = 20 := by simp [smallRaw]

theorem block_align (pos : Nat) (xs : Bytes) :
    (pos+(rawBlock pos xs).length)%8 = 0 := by
  rw [rawBlock,List.length_append,raw_length,List.length_append,List.length_replicate,
    unpack_length,padding]
  omega

theorem putRaw_eq (first : Bool) (xs : Bytes) (pos : Nat)
    (ok : pos%8 = (if first then [false] else []).length) :
    putRaw first xs = pack ((if first then [false] else []) ++ rawBlocks pos xs) := by
  rw [putRaw,rawBlocks]
  dsimp only
  split
  · rfl
  · let start := if first then [false] else []
    let head := xs.take 65536
    let next := pos+(rawBlock pos head).length
    have other := putRaw_eq false (xs.drop 65536) next (block_align pos head)
    change putRaw false _ = pack (rawBlocks next _) at other
    have alignEq : padding (start ++ smallRaw head.length).length = padding (pos+20) := by
      rw [List.length_append,raw_length,padding,padding]
      change pos%8 = start.length at ok
      omega
    rw [other]
    change pack (start ++ smallRaw head.length) ++ (head ++ pack (rawBlocks next _)) =
      pack (start ++ (rawBlock pos head ++ rawBlocks next _))
    rw [← pack_append, ← pack_append,unpack_pack,align,alignEq,rawBlock]
    simp only [List.append_assoc]
termination_by xs.length
decreasing_by
  rw [List.length_drop]
  have : 0 < xs.length := List.length_pos_iff.mpr (by assumption)
  omega

def directStore (xs : Bytes) := putRaw true xs

theorem directStore_eq (xs : Bytes) : directStore xs = store xs :=
  putRaw_eq true xs 1 rfl

theorem direct_roundtrip (s : Standard) {xs : Bytes} {k : Nat} (fit : xs.length ≤ k) :
    decompress s k (directStore xs) = some xs := by
  rw [directStore_eq,store_roundtrip _ fit]

theorem putRaw_size (first : Bool) (xs : Bytes) :
    (putRaw first xs).length = xs.length + 3*((xs.length+65535)/65536) + 1 := by
  rw [putRaw]
  split
  next eq => subst xs; cases first <;> simp [pack_length,stop]
  next ne =>
    have := List.length_pos_iff.mpr ne
    simp only [List.length_append,pack_length,raw_length,putRaw_size false (xs.drop 65536),List.length_take,
      List.length_drop]
    cases first <;> simp only [Bool.false_eq_true,↓reduceIte,List.length_cons,List.length_nil] <;>
      omega
termination_by xs.length
decreasing_by
  rw [List.length_drop]
  omega

end RCompress.Brotli
