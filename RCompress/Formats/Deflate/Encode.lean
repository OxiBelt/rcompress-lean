import RCompress.Formats.Deflate.Streams
import RCompress.Formats.Deflate.Single

namespace RCompress.Deflate
open Wire LZ

/-- Emit an aligned stored block without expanding its data to bits. -/
def storedBlock (last : Bool) (xs : Bytes) :=
  [if last then 1 else 0] ++ little 2 xs.length ++ little 2 (65535-xs.length) ++ xs

theorem stored_length (last : Bool) (xs : Bytes) :
    (storedBlock last xs).length = 5 + xs.length := by simp [storedBlock]; omega

theorem stored_spec {xs : Bytes} {pos : Nat} (le : xs.length ≤ 65535) (aligned : pos % 8 = 0)
    (last : Bool) (h : Bytes) (w : Nat) (rule : Dynamic.Rule) :
    Block rule w pos h last xs (unpack (storedBlock last xs)) := by
  have pad : padding (pos+3) = 5 := by unfold padding; omega
  have bit : unpack [if last then 1 else 0] =
      [last,false,false,false,false,false,false,false] := by cases last <;> rfl
  rw [storedBlock,unpack_append,unpack_append,unpack_append,bit,unpack_little,unpack_little]
  apply Block.stored
  rw [pad]
  exact Stored.write_valid le 5

def store (xs : Bytes) : Bytes :=
  if xs.length ≤ 65535 then storedBlock true xs
  else storedBlock false (xs.take 65535) ++ store (xs.drop 65535)
termination_by xs.length
decreasing_by rw [List.length_drop]; omega

theorem store_bits (rule : Dynamic.Rule) (w : Nat) (xs h : Bytes) (pos : Nat)
    (aligned : pos % 8 = 0) : StreamBits rule w pos h xs (unpack (store xs)) := by
  rw [store]
  split
  next le => exact .last (stored_spec le aligned ..)
  next big =>
    let a := xs.take 65535
    have le : a.length ≤ 65535 := by unfold a; rw [List.length_take]; omega
    have first := stored_spec le aligned false h w rule
    have second := store_bits rule w (xs.drop 65535) (h ++ a)
      (pos + (unpack (storedBlock false a)).length) (by rw [unpack_length]; omega)
    have both := StreamBits.cons first second
    unfold a at both
    rwa [List.take_append_drop,← unpack_append] at both
termination_by xs.length
decreasing_by rw [List.length_drop]; omega

theorem store_size (xs : Bytes) :
    (store xs).length = xs.length + 5 * max 1 ((xs.length + 65534)/65535) := by
  rw [store]
  split
  next le => rw [stored_length]; omega
  next big =>
    rw [List.length_append,stored_length,store_size,List.length_drop,List.length_take]
    omega
termination_by xs.length
decreasing_by rw [List.length_drop]; omega

theorem store_valid (rule : Dynamic.Rule) (w : Nat) (xs h : Bytes) :
    Stream rule w h xs (store xs) :=
  ⟨_,[],store_bits rule w xs h 0 rfl,by decide,(List.append_nil _).symm⟩

theorem store_roundtrip {xs : Bytes} {limit : Nat} (ok : xs.length ≤ limit) :
    inflate limit (store xs) = some xs := inflate_iff.mpr ⟨ok,store_valid ..⟩

def fixedBlock (last : Bool) (ts : List Token) := last :: true :: false :: body fixedLL fixedD ts
def denseBlock (last : Bool) (ts : List Token) :=
  last :: false :: true :: (Dynamic.denseHeader ++
    body Dynamic.dense.ll Dynamic.dense.dd ts)

variable {h xs : Bytes} {ts : List Token}

theorem fixed_block (ok : Expands limits h ts xs) (rule : Dynamic.Rule) (last : Bool) (pos : Nat) :
    Block rule 32768 pos h last xs (fixedBlock last ts) :=
  .fixed ⟨ts,body_encoding.mpr ⟨fixed_ready ok,rfl⟩,ok⟩

theorem dense_block (ok : Expands limits h ts xs) (last : Bool) (pos : Nat) :
    Block .complete 32768 pos h last xs (denseBlock last ts) :=
  .dynamic Dynamic.dense_header ⟨ts,body_encoding.mpr ⟨Dynamic.dense_ready ok,rfl⟩,ok⟩

/-- Compare actual byte counts, including padding and full header costs. -/
def alternatives (xs : Bytes) (ts : List Token) :=
  [store xs,pack (fixedBlock true ts),pack (denseBlock true ts)]

def select (xs : Bytes) (ts : List Token) :=
  (alternatives xs ts).minOn List.length (by simp [alternatives])

theorem selected_valid (ok : Expands limits h ts xs) :
    Stream .complete 32768 h xs (select xs ts) := by
  have mem : select xs ts ∈ alternatives xs ts := List.minOn_mem
  simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with e | e | e <;> rw [e]
  · exact store_valid ..
  · exact (StreamBits.last (fixed_block ok .complete true 0)).pack
  · exact (StreamBits.last (dense_block ok true 0)).pack

theorem selected_min {ys : Bytes} (mem : ys ∈ alternatives xs ts) :
    (select xs ts).length ≤ ys.length := List.apply_minOn_le_of_mem mem

theorem selected_bound (xs : Bytes) (ts : List Token) :
    (select xs ts).length ≤ xs.length + 5 * max 1 ((xs.length + 65534)/65535) := by
  rw [← store_size]
  exact selected_min (List.mem_cons_self ..)

theorem selected_roundtrip (ok : Expands limits [] ts xs) {limit : Nat} (le : xs.length ≤ limit) :
    inflate limit (select xs ts) = some xs := inflate_iff.mpr ⟨le,selected_valid ok⟩

end RCompress.Deflate
