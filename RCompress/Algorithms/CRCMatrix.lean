import RCompress.Algorithms.CRCSelect

namespace RCompress.CRC.Pivot

def rows (p : Plan) (d : Nat) := ((List.range d).map (entries p d)).toArray

/-- For larger distances all queries can start from the free base. -/
def extent (p : Plan) := p.limit/(p.forward+1)

def matrix (p : Plan) := ((List.range (extent p + 1)).map (rows p)).toArray

structure Cache where
  shared : Array Word
  extra : Array (Array (Array Word))

def prepare (p : Plan) : Cache := ⟨base p.limit,matrix p⟩

def Cache.cell (c : Cache) (d r : Nat) :=
  get ((c.extra[d]?.getD #[])[r]?.getD #[])

def Cache.query (c : Cache) (p : Plan) (d n : Nat) : Word :=
  point p d (n%d) (n/d) (get c.shared) (c.cell d (n%d))

variable {d r n i : Nat} {p : Plan}

theorem needed (live : r < d) (ok : i < (p.row d r).count) :
    d ≤ extent p := by
  have pos : 0 < d := by omega
  have room : (p.row d r).start < (p.row d r).stop := by
    apply Nat.lt_of_not_ge
    intro missing
    have empty : (p.row d r).count = 0 := by
      rw [RCompress.Pivot.Grid.count,Nat.sub_eq_zero_of_le (by omega),LZ.rounds,ite_eq_left rfl]
    omega
  have h := (covers pos p r (p.row d r).start).mp ⟨Nat.le_max_left ..,room⟩
  have fit : p.forward+1 ≤ (p.row d r).start := Nat.le_max_right ..
  have le := Nat.mul_le_mul_left d fit
  exact (Nat.le_div_iff_mul_le (Nat.zero_lt_succ _)).mpr (Nat.le_trans le (by omega))

theorem paid (live : r < d) (p : Plan) : Pays p d r ((prepare p).cell d r) := by
  intro i ok
  have room : d < extent p + 1 := Nat.lt_succ_of_le (needed live ok)
  simp only [Cache.cell,prepare,matrix,rows,List.getElem?_toArray,List.getElem?_map,
    List.getElem?_range room,List.getElem?_range live,Option.map_some,Option.getD_some]
  exact produced live p _ ok

theorem query_eq (pos : 0 < d) (lo : p.first ≤ n) (hi : n ≤ p.limit) :
    (prepare p).query p d n = factor d n :=
  lookup pos lo hi (paid (Nat.mod_lt n pos) p)

def Cache.hybrid (c : Cache) (p : Plan) (d n : Nat) :=
  if p.first ≤ n ∧ n ≤ p.limit then c.query p d n else shortFactor d n

theorem hybrid_eq (p : Plan) (d n : Nat) (pos : 0 < d) :
    (prepare p).hybrid p d n = factor d n := by
  rw [Cache.hybrid]
  split
  next h => exact query_eq pos h.1 h.2
  next => exact short_eq _ _ pos

theorem correct (p : Plan) (seed : Word) :
    LZ.Preserves (scheduleWith ((prepare p).hybrid p)) (run seed) :=
  preserves (hybrid_eq p) seed

end RCompress.CRC.Pivot
