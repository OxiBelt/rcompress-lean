import RCompress.Algorithms.CRCGrid

namespace RCompress.CRC.Pivot

/-- M(i) is shared across every distance and all residual classes. -/
def base (limit : Nat) := ((List.range (limit+1)).map multiplier).toArray

def get (a : Array Word) (i : Nat) := a[i]?.getD 0

theorem baseSize (limit : Nat) : (base limit).size = limit+1 := by simp [base]

theorem baseOK (limit : Nat) (i : Nat) (le : i ≤ limit) :
    get (base limit) i = multiplier i := by
  simp only [get,base,List.getElem?_toArray,List.getElem?_map,List.getElem?_range
    (show i < limit+1 by omega),Option.map_some,Option.getD_some]

def selected (p : Plan) (d r q : Nat) (m : Nat → Word) (load : Nat → Word) :=
  if q ≤ p.forward then m r else load ((p.row d r).slot q)

def point (p : Plan) (d r q : Nat) (m : Nat → Word) (load : Nat → Word) :=
  patch m d r q ((p.row d r).pivot q) (selected p d r q m load)

def Pays (p : Plan) (d r : Nat) (load : Nat → Word) :=
  ∀ i, i < (p.row d r).count → load i = chain d r ((p.row d r).point i)

variable {d r q n : Nat} {p : Plan} {m load : Nat → Word}

theorem produced (live : r < d) (p : Plan) : Pays p d r (get (entries p d r)) := by
  intro i ok
  rw [get,stored live ok];rfl

theorem source (live : r < d) (low : p.first ≤ r+d*q) (high : r+d*q ≤ p.limit)
    (ready : ∀ i ≤ p.limit, m i = multiplier i) (paid : Pays p d r load) :
    selected p d r q m load = chain d r ((p.row d r).pivot q) ∧
    r+d*((p.row d r).pivot q) ≤ p.limit := by
  have pos : 0 < d := by omega
  rw [selected,RCompress.Pivot.Grid.pivot]
  change (if q ≤ p.forward then _ else _) = chain d r (if q ≤ p.forward then _ else _) ∧
    r+d*(if q ≤ p.forward then _ else _) ≤ p.limit
  by_cases small : q ≤ p.forward
  · simp only [small,↓reduceIte,ready r (by omega),start,Nat.mul_zero,Nat.add_zero]
    exact ⟨trivial,by omega⟩
  · obtain ⟨le,lt⟩ := (covers pos p r q).mpr ⟨low,high⟩
    have s : (p.row d r).start ≤ q := Nat.max_le.mpr ⟨le,Nat.lt_of_not_ge small⟩
    have ok := RCompress.Pivot.Grid.index s lt
    simp only [small,↓reduceIte]
    exact ⟨paid _ ok,(bounds pos ok).2⟩

theorem compute (live : r < d) (low : p.first ≤ r+d*q) (high : r+d*q ≤ p.limit)
    (ready : ∀ i ≤ p.limit, m i = multiplier i) (paid : Pays p d r load) :
    point p d r q m load = factor d (r+d*q) := by
  obtain ⟨a,b⟩ := source live low high ready paid
  rw [point,a,patched ready _ _ b high,fromFactor live]

theorem lookup (pos : 0 < d) (low : p.first ≤ n) (high : n ≤ p.limit)
    (paid : Pays p d (n%d) load) :
    point p d (n%d) (n/d) (get (base p.limit)) load = factor d n := by
  have h := compute (Nat.mod_lt n pos) (q := n/d) (by rwa [Nat.mod_add_div] : p.first ≤ _)
    (by rwa [Nat.mod_add_div]) (baseOK _) paid
  rwa [Nat.mod_add_div] at h

end RCompress.CRC.Pivot
