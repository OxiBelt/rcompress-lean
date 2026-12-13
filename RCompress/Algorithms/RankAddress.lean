import RCompress.Cost.RankBudget

namespace RCompress.CRC.Pivot

/-- Drop the unused prefix for distance zero. Entry d−1 gives the
    number of complete words before distance d. -/
def offsets (p : Plan) : Array UInt16 :=
  let lens := (List.range (extent p)).map (seats p)
  (((lens.scanl (·+·) 0).drop 1).map UInt16.ofNat).toArray

def address (a : Array UInt16) (d : Nat) : Nat := (a[d-1]?.getD 0).toNat

@[simp] theorem offsets_size (p : Plan) : (offsets p).size = extent p := by
  simp [offsets]

variable {p : Plan} {i d r j : Nat}

theorem concrete (pos : 0 < d) (le : d ≤ extent p) (small : p.limit ≤ 258) :
    address (offsets p) d = directory p d := by
  have bound := Nat.le_trans le (extent_le p)
  have tiny := smallDir d (by omega : d ≤ p.limit+1) small
  simp only [address,offsets,List.getElem?_toArray,List.getElem?_map,List.getElem?_drop,
    show 1+(d-1) = d by omega,List.getElem?_scanl,List.length_map,List.length_range,
    le,↓reduceIte,Option.map_some,Option.getD_some,← List.map_take,List.take_range,
    Nat.min_eq_left le,← List.sum_eq_foldl]
  exact Nat.mod_eq_of_lt tiny

def cellValue (p : Plan) (d index : Nat) :=
  let r := index%d
  let j := index/d
  shortFactor d (r+d*((p.row d r).point j))

def chunk (p : Plan) (d : Nat) := (List.range (seats p d)).map (cellValue p d)

@[simp] theorem chunk_length (p : Plan) (d : Nat) : (chunk p d).length = seats p d := by
  simp [chunk]

theorem value (all : p.first = 0) (live : r < d) (ok : i < (p.row d r).count) :
    (chunk p d)[d*i+r]? = some (chain d r ((p.row d r).point i)) := by
  have pos : 0 < d := by omega
  simp only [chunk,List.getElem?_map,List.getElem?_range ((rank all live i).mp ok),Option.map_some,
    cellValue,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt live,Nat.mul_add_div pos,
    Nat.div_eq_of_lt live,Nat.add_zero,short_eq _ _ pos,fromFactor live]

def data (p : Plan) := ((List.range (extent p+1)).flatMap (chunk p)).toArray

theorem data_size (all : p.first = 0) : (data p).size = quote p := by
  simp only [data,List.size_toArray,List.length_flatMap,chunk_length,total all]

theorem block (inside : d ≤ extent p) (index : j < seats p d) :
    (data p)[directory p d+j]? = (chunk p d)[j]? := by
  let items := List.range (extent p+1)
  have h : d < items.length := by simp only [items,List.length_range];omega
  have id : items[d] = d := List.getElem_range h
  have prefixEq : items.take d = List.range d := by
    rw [show items = List.range (extent p+1) from rfl,List.take_range,
      Nat.min_eq_left (by omega)]
  have eq := (List.take_append_drop d items).symm
  rw [List.drop_eq_getElem_cons h,id,prefixEq] at eq
  have len : ((List.range d).flatMap (chunk p)).length = directory p d := by
    simp only [List.length_flatMap,chunk_length,directory]
  rw [data,List.getElem?_toArray,show List.range (extent p+1) = _ from eq,
    List.flatMap_append,List.flatMap_cons,List.getElem?_append_right (by rw [len];omega),
    len,Nat.add_sub_cancel_left,List.getElem?_append_left (by rwa [chunk_length])]

end RCompress.CRC.Pivot
