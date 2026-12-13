import RCompress.Algorithms.RankAddress
import RCompress.Algorithms.PivotBisect

namespace RCompress.CRC.Pivot

structure Packed where
  shared : Array Word
  directory : Array UInt16
  extra : Array Word

def pack (p : Plan) : Packed := ⟨base p.limit,offsets p,data p⟩

def Packed.atSlot (c : Packed) (d r i : Nat) :=
  get c.extra (address c.directory d + (d*i+r))

def Packed.query (c : Packed) (p : Plan) (d n : Nat) :=
  point p d (n%d) (n/d) (get c.shared) (c.atSlot d (n%d))

def Packed.hybrid (c : Packed) (p : Plan) (d n : Nat) :=
  if n ≤ p.limit then c.query p d n else shortFactor d n

def Packed.bytes (c : Packed) := 4*c.shared.size + 2*c.directory.size + 4*c.extra.size

variable {p : Plan} {d r n : Nat}

theorem flatPaid (all : p.first = 0) (small : p.limit ≤ 258) (live : r < d) :
    Pays p d r ((pack p).atSlot d r) := by
  intro i ok
  have inside := needed live ok
  simp only [Packed.atSlot,pack,get,concrete (by omega : 0 < d) inside small,
    block inside ((rank all live i).mp ok),value all live ok,Option.getD_some]

theorem flat_eq (all : p.first = 0) (small : p.limit ≤ 258) (d n : Nat) (pos : 0 < d) :
    (pack p).hybrid p d n = factor d n := by
  rw [Packed.hybrid];split
  next h =>
    exact lookup pos (by omega : p.first ≤ n) h (flatPaid all small (Nat.mod_lt n pos))
  next => exact short_eq _ _ pos

theorem preservesFlat (all : p.first = 0) (small : p.limit ≤ 258) (seed : Word) :
    LZ.Preserves (scheduleWith ((pack p).hybrid p)) (run seed) :=
  preserves (flat_eq all small) seed

def quick (p : Plan) := directory p (extent p+1)

theorem quick_eq (all : p.first = 0) : quick p = quote p := total all

theorem footprint (all : p.first = 0) :
    (pack p).bytes = 4*(p.limit+1)+2*extent p+4*quote p := by
  simp only [Packed.bytes,pack,baseSize,offsets_size,data_size all]

theorem smallBytes (all : p.first = 0) (small : p.limit ≤ 258) : (pack p).bytes ≤ 135196 := by
  have le := extent_le p
  have cmp := dirLe p (Nat.add_le_add_right le 1)
  have h := triangle p p.limit (Nat.le_refl _)
  have right : p.limit*(p.limit+1) ≤ 258*259 := Nat.mul_le_mul small (by omega)
  rw [Nat.mul_assoc] at h
  rw [footprint all,← quick_eq all,quick]
  omega

def choose (limit : Nat) (both : Bool) (slots : Nat) :=
  bisect (fun h => quick (reach 0 limit both h) ≤ slots) 0 limit

theorem sameChoice (limit : Nat) (both : Bool) (slots : Nat) :
    choose limit both slots = pick 0 limit both slots := by
  unfold choose pick
  have e : (fun h => quick (reach 0 limit both h)) = (fun h => quote (reach 0 limit both h)) := by
    funext h;exact quick_eq rfl
  simp only [show ∀ h, quick (reach 0 limit both h) = quote (reach 0 limit both h) from congrFun e]

end RCompress.CRC.Pivot
