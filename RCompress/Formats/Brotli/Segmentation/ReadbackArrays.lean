import RCompress.Formats.Brotli.Segmentation.PreparedEngines

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

structure Page where
  dict : Dictionary
  masks : Array (Array UInt64)

namespace Page

def rows (m : Layout) (limit : Nat) (w : WordList) (k : Nat) :=
  (List.range k).map fun i => Cached.seed m limit w (i+4)

def make (m : Layout) (limit : Nat) (d : Dictionary) : Page :=
  ⟨d,(rows m limit d.words 28).toArray⟩

def get (m : Layout) (p : Page) (n id : Nat) :=
  if 4 ≤ n ∧ n ≤ 31 then
    Cached.get m p.dict n (p.masks[n-4]?.getD #[]) id
  else p.dict.get n id

theorem size (m : Layout) (limit : Nat) (d : Dictionary) :
    (make m limit d).masks.size = 28 := by simp [make,rows]

theorem retrieve (m : Layout) (limit : Nat) (d : Dictionary) {n : Nat}
    (lo : 4 ≤ n) (hi : n ≤ 31) :
    (make m limit d).masks[n-4]? = some (Cached.seed m limit d.words n) := by
  simp only [make,rows,List.getElem?_toArray,List.getElem?_map,
    List.getElem?_range (by omega : n-4 < 28),Option.map_some,Nat.sub_add_cancel lo]

theorem getEq (m : Layout) (limit : Nat) (d : Dictionary) (n id : Nat) :
    get m (make m limit d) n id = d.get n id := by
  rw [get]
  split
  next h => rw [retrieve m limit d h.1 h.2]; exact Cached.lookup ..
  next => rfl

theorem ref {d : Dictionary} {n id : Nat} {out : Bytes} (m : Layout) (limit : Nat) :
    get m (make m limit d) n id = some out ↔ d.Ref n id out := by
  rw [getEq,Dictionary.get_iff]

def slots (p : Page) := (p.masks.toList.map Array.size).sum

def usage (w : WordList) (limit : Nat) (k : Nat) :=
  ((List.range k).map fun i => min limit (population w.depths (i+4))).sum

theorem cost (m : Layout) (limit : Nat) (d : Dictionary) :
    (make m limit d).slots = usage d.words limit 28 := by
  simp [slots,make,rows,List.map_map,Function.comp_def,Cached.length,usage]

theorem charges (w : WordList) (limit k : Nat) :
    usage w limit k ≤ k*limit ∧ 4*usage w limit k ≤ offset w.depths (k+4) := by
  induction k with
  | zero => simp [usage]
  | succ k ih =>
    have h : usage w limit (k+1) = usage w limit k+min limit (population w.depths (k+4)) := by
      simp [usage,List.range_succ]
    rw [h,Nat.succ_mul,Nat.mul_add,show k+1+4 = k+4+1 by omega,offset]
    have a := Nat.mul_le_mul (show 4 ≤ k+4 by omega)
      (Nat.min_le_right limit (population w.depths (k+4)))
    omega

theorem offset_limit (ds : List Nat) (i : Nat) : offset ds i ≤ offset ds ds.length := by
  induction i with
  | zero => simp [offset]
  | succ i ih =>
    by_cases h : i < ds.length
    · exact offset_mono _ h
    · simp only [offset,population,List.getElem?_eq_none (Nat.le_of_not_gt h)]
      simpa using ih

theorem bounds (m : Layout) (limit : Nat) (d : Dictionary) (ok : d.words.Valid) :
    (make m limit d).slots ≤ 28*limit ∧ 4*(make m limit d).slots ≤ d.words.data.size := by
  rw [cost,← ok]
  exact ⟨(charges ..).1,Nat.le_trans (charges ..).2 (offset_limit ..)⟩
end Page

end Tile

end RCompress.Brotli.Segment
