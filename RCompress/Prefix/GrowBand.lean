import RCompress.Prefix.LastInterval

namespace RCompress.PrefixCode.Threshold.Slice

abbrev Line (w : Nat) := Array (Array (BitVec w))

variable {B w j b x n : Nat} {f : Oracle}

def existing (line : Line w) (B j b x : Nat) : Nat :=
  if x ≤ 1 then x
  else
    let data := line[x-2]?.getD #[]
    (data[b-lo B j x]?.getD 0).toNat

def extend (line : Line w) (B j x : Nat) (f : Oracle) :=
  ((List.range (span B j (x+1))).map fun i =>
    let b := lo B j (x+1) + i
    BitVec.ofNat w (existing line B j b x + finish f (j+1) x (b-x) (9-j))).toArray

/-- Band n contains prices before child n+2. -/
def growLine (B w j : Nat) (f : Oracle) : Nat → Line w
  | 0 => #[]
  | n+1 =>
    let prev := growLine B w j f n
    prev.push (extend prev B j (n+1) f)

def Matches (line : Line w) (B j : Nat) :=
  ∀ i, i < line.size → line[i]? = some (band (Cache.build 10) B w j (i+2))

theorem existing_eq {line : Line w} (cap : Covers B w) (done : Matches line B j)
    (early : j < 8) (known : x ≤ line.size+1) (live : Ready B j b x) :
    existing line B j b x = price (9-j) b x := by
  rw [existing]
  split
  next => exact (tiny _ _ (by assumption)).symm
  next big =>
    have side := index (by omega : 0 < x) live
    have min := ((interval (by omega : 0 < x)).mp live).2.1
    rw [done (x-2) (by omega),show x-2+2 = x by omega]
    simp only [band,Option.getD_some,List.getElem?_toArray,List.getElem?_map,
      List.getElem?_range side,Option.map_some,BitVec.toNat_ofNat,Nat.add_sub_of_le min]
    rw [Cache.prefix_eq (by decide) (by omega) (Nat.le_trans live.1 cap.1)
      (Nat.le_succ_of_le live.2.1)]
    exact Nat.mod_eq_of_lt (cap.2 _ _ _ live (by omega))

theorem extend_eq {line : Line w} (cap : Covers B w) (done : Matches line B j)
    (early : j < 8) (known : x ≤ line.size+1) (possible : x+1 ≤ ceiling j)
    (future : Later B (j+1) f) :
    extend line B j x f = band (Cache.build 10) B w j (x+1) := by
  rw [extend,band]
  apply congrArg List.toArray
  apply List.map_congr_left
  intro i hit
  have live := all (B := B) (j := j) (Nat.zero_lt_succ x)
    (Nat.le_trans possible (Nat.min_le_right ..)) (List.mem_range.mp hit)
  have prev : Ready B j (lo B j (x+1)+i) x :=
    ⟨live.1,Nat.le_of_succ_le live.2.1,down live.2.2 (Nat.le_succ _)⟩
  dsimp only
  rw [existing_eq cap done early known prev,advance future early live,
    Cache.prefix_eq (by decide) (by omega) (Nat.le_trans live.1 cap.1)
      (Nat.le_succ_of_le live.2.1)]
  rfl

theorem size_grow (B w j n : Nat) (f : Oracle) : (growLine B w j f n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [growLine,ih]

theorem invariant (cap : Covers B w) (early : j < 8) (future : Later B (j+1) f)
    (limit : n < ceiling j) :
    Matches (growLine B w j f n) B j := by
  induction n with
  | zero => intro i hi; contradiction
  | succ n ih =>
    have done := ih (by omega)
    intro i live
    rw [size_grow] at live
    rw [growLine,Array.getElem?_push,size_grow]
    split
    next eq =>
      subst i
      rw [extend_eq cap done early (by rw [size_grow]; exact Nat.le_refl _) (by omega) future]
    next => exact done i (by rw [size_grow]; omega)

theorem grow_eq (cap : Covers B w) (early : j < 8) (future : Later B (j+1) f) :
    growLine B w j f (ceiling j-1) = makeRow (Cache.build 10) B w j := by
  have positive : 0 < ceiling j := Nat.lt_min.mpr ⟨by decide,Nat.two_pow_pos _⟩
  have same : Matches (growLine B w j f (ceiling j-1)) B j :=
    invariant cap early future (by omega)
  apply Array.ext (by simp [size_grow,makeRow])
  intro i hi hj
  have eq := same i hi
  rw [size_grow] at hi
  apply Option.some.inj
  rw [← Array.getElem?_eq_getElem (by rw [size_grow]; exact hi),eq,
    ← Array.getElem?_eq_getElem hj,makeRow,List.getElem?_toArray,List.getElem?_map,
    List.getElem?_range hi]
  rfl

end RCompress.PrefixCode.Threshold.Slice
