import RCompress.Formats.Container.TileRegister

namespace RCompress.Container.Tiles.Register

def seed : Nat → Counts
  | 0 => pack base
  | n+1 => shift n (seed n)

def back (n : Nat) (z : Counts) : Counts :=
  if 3 < n then ⟨(z.d-z.c) >>> 1,z.a,z.b,z.c⟩ else z

theorem window (n : Nat) : seed n = pack (lag n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [seed,ih,shifted]

theorem direct {n : Nat} (ok : n ≤ 103) : (seed n).d.toNat = count n := by
  rw [window,lane,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (bound ok)]

theorem lower {n : Nat} (ok : n+4 ≤ 103) :
    (seed (n+4)).c.toNat = count (n+3) := by
  rw [← direct (n := n+3) (by omega),seed,shift,ite_eq_right (by omega)]

theorem first {n : Nat} (ok : n+3 ≤ 103) : (seed (n+3)).a.toNat = count n := by
  rw [window]
  change (BitVec.ofNat 64 (count n)).toNat = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (bound (by omega))]

theorem rewind {n : Nat} (ok : n+1 ≤ 103) :
    back (n+1) (seed (n+1)) = seed n := by
  rcases n with _|⟨_|⟨_|k⟩⟩
  · rfl
  · rfl
  · rfl
  · change back (k+4) (seed (k+4)) = seed (k+3)
    have high := direct (n := k+4) ok
    have low := lower (n := k) ok
    have le : (seed (k+4)).c ≤ (seed (k+4)).d := by
      rw [BitVec.le_def,high,low]
      exact next _
    have prev : ((seed (k+4)).d-(seed (k+4)).c) >>> 1 = (seed (k+3)).a := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight,BitVec.toNat_sub_of_le le,high,low,
        first (by omega),recurrence,Nat.shiftRight_eq_div_pow]
      omega
    rw [back,ite_eq_left (by omega),prev]
    rw [show seed (k+4) = shift (k+3) (seed (k+3)) from rfl,shift,ite_eq_right (by omega)]

end RCompress.Container.Tiles.Register

namespace RCompress.Container.Tiles.Register

def read : Nat → Counts → Lane → Word → Word
  | 0, _, _, out => out
  | 1, _, _, out => none::out
  | 2, _, _, out => none::none::out
  | 3, _, _, out => none::none::none::out
  | n+4, z, i, out =>
    let w := back (n+4) z
    if i.toNat < z.c.toNat then read (n+3) w i (none::out)
    else
      let j := i-z.c
      let v := back (n+1) (back (n+2) (back (n+3) w))
      if j.toNat < w.a.toNat then read n v j (some false::out)
      else read n v (j-w.a) (some true::out)

theorem read_eq (n : Nat) (ok : n ≤ 103) (i : Lane) (out : Word) :
    read n (seed n) i out = (Tiles.decode n i.toNat).reverse ++ out := by
  induction n using words.induct generalizing i out with
  | case1 | case2 | case3 | case4 => rfl
  | case5 n left right =>
    rw [read,Tiles.decode]
    have a := lower (n := n) ok
    have b := first (n := n) (by omega)
    have s := rewind (n := n+3) ok
    simp only [s,a]
    split
    · rw [left (by omega)];simp [List.append_assoc]
    next high =>
      have cost : (seed (n+4)).c ≤ i := by rw [BitVec.le_def,a];omega
      have diff := BitVec.toNat_sub_of_le cost
      rw [a] at diff
      have same : i.toNat-count (n+3) < count n ↔ i.toNat < count (n+3)+count n := by omega
      simp only [rewind (n := n+2) (by omega),rewind (n := n+1) (by omega),
        rewind (n := n) (by omega),b,diff,same]
      split
      · rw [right (by omega),diff];simp [List.append_assoc]
      next last =>
        have le : (seed (n+3)).a ≤ i-(seed (n+4)).c := by
          rw [BitVec.le_def,b,diff];omega
        rw [right (by omega),BitVec.toNat_sub_of_le le,diff,b]
        simp [List.append_assoc]

end RCompress.Container.Tiles.Register


namespace RCompress.Container.Tiles.Register

def unpack (n : Nat) (i : Lane) : Option Word :=
  if n ≤ 103 then
    let z := seed n
    if i.toNat < z.d.toNat then some (read n z i []) else none
  else none

theorem refinement {n : Nat} (ok : n ≤ 103) (i : Lane) :
    unpack n i = Snapshot.load n i.toNat := by
  simp only [unpack,ok,↓reduceIte,direct ok,read_eq n ok,List.append_nil,
    Snapshot.reads,Snapshot.restore,Snapshot.count_eq,count]

theorem rejected (n : Nat) (i : Lane) :
    unpack n i = none ↔ 103 < n ∨ count n ≤ i.toNat := by
  by_cases le : n ≤ 103
  · rw [refinement le,Snapshot.rejects];omega
  · simp [unpack,le,Nat.lt_of_not_ge le]

theorem roundtrip {xs : Word} {z : Live} (ok : save xs = some z) :
    unpack z.extent z.value = some xs := by
  rw [refinement (output ok).2.1,restore ok]

theorem canonical {n : Nat} {i : Lane} {xs : Word} (ok : unpack n i = some xs) :
    ∃ z, save xs = some z ∧ z.extent = n ∧ z.value = i := by
  have valid : ¬(103 < n ∨ count n ≤ i.toNat) := by rw [← rejected,ok];simp
  have le : n ≤ 103 := by omega
  rw [refinement le,Snapshot.reads] at ok
  obtain ⟨ys,h,span',rank'⟩ := Snapshot.onto (n := n) (i := i.toNat) (by omega)
  rw [h] at ok
  cases ok
  have saved : save xs = some (expected xs.reverse) := by rw [fits,span',ite_eq_left le]
  obtain ⟨a,_,b,_⟩ := output saved
  exact ⟨_,saved,a.trans span',BitVec.eq_of_toNat_eq (b.trans rank')⟩

end RCompress.Container.Tiles.Register
