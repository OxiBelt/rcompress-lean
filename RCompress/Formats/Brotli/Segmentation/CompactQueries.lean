import RCompress.Formats.Brotli.Segmentation.TileReadback

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

inductive Layout where
  | compact
  | flat
  deriving BEq, Repr, DecidableEq

structure Record where
  ends : Nat
  marks : Nat
  deriving BEq, Repr, DecidableEq

def record (c : Nat) : Record :=
  ⟨Joint.paired (sample c),masks (sample c)⟩

def Record.pack (r : Record) := r.ends + 8192*shrink r.marks
def Record.openWord (n : Nat) : Record := ⟨n%8192,decode (n/8192)⟩

def flat : Array UInt32 :=
  ((List.range 625).map fun c => UInt32.ofNat (record c).pack).toArray

def read : Layout → Nat → Record
  | .compact,c => let t := make c;⟨t.ends,t.starts⟩
  | .flat,c => Record.openWord (flat[c]?.getD 0).toNat

def Record.transition (r : Record) : Rewrite → Nat
  | .ferment => r.ends%27
  | .shift _ => r.ends/27

def Record.inner (r : Record) (op : Rewrite) (q : Nat) := inside r.marks op q

theorem packBound (c : Nat) : (record c).pack < 2^25 := by
  have a : Joint.paired (sample c) < 6912 := Joint.size (Joint.admissible _)
  have b := fit (masks (sample c))
  simp only [record,Record.pack];omega

theorem openWord (c : Nat) : Record.openWord (record c).pack = record c := by
  have a : Joint.paired (sample c) < 8192 :=
    Nat.lt_trans (Joint.size (Joint.admissible _)) (by decide)
  have h := restored ⟨_,low c⟩
  change decode (shrink (pattern (address c))) = _ at h
  rw [expand] at h
  simp only [Record.openWord,record,Record.pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a,
    Nat.add_mul_div_left _ _ (by decide : 0 < 8192),Nat.div_eq_of_lt a,Nat.zero_add,h]

theorem read_eq (method : Layout) {c : Nat} (lo : c < 625) :
    read method c = record c := by
  cases method with
  | compact => simp only [read,(outputs lo).1,(outputs lo).2,record]
  | flat =>
    have le := packBound c
    simp only [read,flat,List.getElem?_toArray,List.getElem?_map,List.getElem?_range lo,
      Option.map_some,Option.getD_some,UInt32.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega : (record c).pack < 2^32),openWord]

theorem summarizes (method : Layout) {xs : Bytes} (len : xs.length = 4) (op : Rewrite) :
    (read method (code xs)).transition op = summary op xs := by
  rw [read_eq method (small _)]
  cases op with
  | ferment => rw [record,Record.transition,exitEq len,Joint.right]
  | shift p => rw [record,Record.transition,exitEq len,Joint.left xs p]

theorem reports (method : Layout) {xs : Bytes} (len : xs.length = 4) (op : Rewrite)
    {q : Nat} (lo : q < Segment.width op) :
    (read method (code xs)).inner op q = flags op q xs := by
  rw [read_eq method (small _),record,Record.inner,interiorEq len,interior len op lo]

def Layout.bytes : Layout → Nat
  | .compact => codes.size+2*exits.size+2*patterns.size
  | .flat => 4*Tile.flat.size

theorem totals : Layout.compact.bytes = 1215 ∧ Layout.flat.bytes = 2500 := by
  exact ⟨footprint,by simp [Layout.bytes,flat]⟩

end Tile

end RCompress.Brotli.Segment
