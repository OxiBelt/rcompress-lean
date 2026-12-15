import RCompress.Formats.Container.TilePredict

namespace RCompress.Container.Tiles.Aggregate.Lookup

open Register

def unpack (n : Nat) (z : Counts) (j : Nat) : Word :=
  Register.read n z (BitVec.ofNat 64 j) []

theorem inside {n i : Nat} (ok : n ≤ 103) (lo : offset n ≤ i) (hi : i < offset (n+1)) :
    some (unpack n (seed n) (i-offset n)) = Aggregate.read 103 i := by
  have small : i-offset n < count n := by rw [offset] at hi;omega
  obtain ⟨ts,restored,sz,key⟩ := Snapshot.onto small
  have original : save ts = i := by rw [save,sz,key];omega
  rw [← original, inverse (show span ts ≤ 103 by omega)]
  rw [original,unpack,read_eq n ok,List.append_nil,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans small (bound ok))]
  unfold count at small
  rw [Snapshot.restore,Snapshot.count_eq,ite_eq_left small] at restored
  exact restored

def split (i n : Nat) (z : Counts) : Word :=
  let a := (origin n z).toNat
  let b := a + z.d.toNat
  if i < b then unpack n z (i-a)
  else unpack (n+1) (shift n z) (i-b)

theorem origin_exact {n : Nat} (ok : n ≤ 103) :
    (origin n (seed n)).toNat = offset n := by
  have max : offset 103 < 2^65 := by decide +kernel
  rw [window,position ok,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (mono ok) max)]

theorem pivot {i : Nat} (big : 4 ≤ i) (small : i < 36451839895095363876) :
    let n := Predict.start i
    some (split i n (seed n)) = Aggregate.read 103 i := by
  let n := Predict.start i
  have cap : i < 2^65 := by omega
  obtain ⟨lo,hi,le⟩ := Predict.close big cap
  change some (split i n (seed n)) = _
  have ok : n ≤ 103 := le
  rw [split,origin_exact ok,direct ok]
  have b : offset n+count n = offset (n+1) := rfl
  simp only [b]
  split
  next hit => exact inside ok lo hit
  next after =>
    have loc := (Predict.valid cap).mpr small
    rw [Predict.locate,ite_eq_right (by omega)] at loc
    change (if i < offset (n+1) then n else n+1) ≤ 103 at loc
    rw [ite_eq_right after] at loc
    exact inside loc (Nat.le_of_not_gt after) hi

end RCompress.Container.Tiles.Aggregate.Lookup

namespace RCompress.Container.Tiles.Aggregate.Lookup

def probe (build : Nat → Register.Counts) (v : Mixed) : Option Word :=
  let i := v.toNat
  if i < 4 then some (List.replicate i none)
  else if i < 36451839895095363876 then
    let n := Predict.start i
    some (split i n (build n))
  else none

def Good (build : Nat → Register.Counts) :=
  ∀ i, 4 ≤ i → i < 36451839895095363876 →
    build (Predict.start i) = Register.seed (Predict.start i)

theorem reference {build : Nat → Register.Counts} (ok : Good build) (v : Mixed) :
    probe build v = Aggregate.read 103 v.toNat := by
  rw [probe]
  generalize v.toNat = i
  split
  next tiny =>
    have eq : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases eq with rfl|rfl|rfl|rfl <;> decide +kernel
  next active =>
    split
    next fit =>
      have big := Nat.le_of_not_gt active
      dsimp only
      rw [ok i big fit]
      exact pivot big fit
    next bad =>
      apply Eq.symm
      rw [Aggregate.rejects]
      exact Nat.le_of_not_gt bad

def restore (c : Convention) (v : Mixed) :=
  (probe Register.seed v).map (initial c)

theorem same (c : Convention) (v : Mixed) :
    restore c v = Aggregate.restore c v := by
  rw [restore,reference (by intro _ _ _;rfl)]
  rfl

theorem roundtrip {c : Convention} {xs : Bytes} {v : Mixed} (ok : encode c xs = some v) :
    restore c v = some xs := by rw [same,Aggregate.roundtrip ok]

theorem canonical {c : Convention} {v : Mixed} {xs : Bytes} (ok : restore c v = some xs) :
    encode c xs = some v := Aggregate.canonical ((same ..).symm.trans ok)

end RCompress.Container.Tiles.Aggregate.Lookup
