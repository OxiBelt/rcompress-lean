import RCompress.Formats.Zlib.Preset.JointMinimum

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Signature

structure Table where
  length : Nat
  rows : Array UInt32

def blocks (len : Nat) := (len+8)/9

def group (xs : Array Code) (j : Nat) := (xs.extract (9*j) (9*j+9)).toList

def build (xs : Array Code) : Table :=
  ⟨xs.size,Array.ofFn fun j : Fin (blocks xs.size) => UInt32.ofNat (digits (group xs j.val))⟩

def Table.get (t : Table) (i : Nat) : Option Code :=
  if i < t.length then t.rows[i/9]?.map (fun w => readAt w.toNat (i%9)) else none

theorem blockSize (xs : Array Code) (j : Nat) : (group xs j).length ≤ 9 := by
  rw [group,Array.length_toList,Array.size_extract];omega

theorem groupFits (xs : Array Code) (j : Nat) : digits (group xs j) < 2^32 :=
  Nat.lt_of_lt_of_le (compact _)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 11) (blockSize xs j)) (by decide))

theorem rowAt (xs : Array Code) {i : Nat} (live : i < xs.size) :
    xs[i]? = some (readAt (digits (group xs (i/9))) (i%9)) := by
  have hit : i%9 < (group xs (i/9)).length := by
    rw [group,Array.length_toList,Array.size_extract];omega
  have h := field hit
  simp only [group,Array.getElem?_toList,Array.getElem?_extract] at h
  rw [ite_eq_left (by omega : i%9 < min (9*(i/9)+9) xs.size - 9*(i/9)),
      Nat.div_add_mod] at h
  exact h

theorem found (xs : Array Code) (i : Nat) : (build xs).get i = xs[i]? := by
  rw [Table.get]
  split
  next h =>
    change i < xs.size at h
    simp only [build]
    have inside : i/9 < blocks xs.size := by unfold blocks;omega
    rw [Array.getElem?_ofFn,dite_eq_left inside,Option.map_some,UInt32.toNat_ofNat',
      Nat.mod_eq_of_lt (groupFits xs (i/9))]
    exact (rowAt xs h).symm
  next h => exact (Array.getElem?_eq_none (Nat.le_of_not_gt h)).symm

theorem payload (xs : Array Code) :
    4*(build xs).rows.size = 4*((xs.size+8)/9) := by simp [build,blocks]

theorem answers (xs : Entries) {i : Nat} (h : i < xs.length) {q : Query} (ok : q.Valid) :
    ((build (classes xs).toArray).get i).map (fun c => lookupCode c.val q) = some true ↔
      q.Agrees xs[i].1 xs[i].2 := by
  rw [found,List.getElem?_toArray,classes,List.getElem?_map,List.getElem?_eq_getElem h,
    Option.map_some,Option.map_some,Option.some.injEq]
  exact (achieved _ _).2 q ok

end Signature

end RCompress.Zlib.Preset
