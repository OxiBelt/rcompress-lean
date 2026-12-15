import RCompress.Formats.Container.TileAnchors

namespace RCompress.Container.Tiles.Aggregate.Anchors

open Register

def ahead (a : Nat) (z : Counts) : Nat → Counts
  | 0 => z
  | k+1 => ahead (a+1) (shift a z) k

def retreat (a : Nat) (z : Counts) : Nat → Counts
  | 0 => z
  | k+1 => retreat (a-1) (Register.back a z) k

theorem advance (a k : Nat) : ahead a (seed a) k = seed (a+k) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [ahead,← seed,ih,show a+1+k = a+k.succ by omega]

theorem reverse (a k : Nat) (cap : a ≤ 103) (lo : k ≤ a) :
    retreat a (seed a) k = seed (a-k) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    cases a with
    | zero => omega
    | succ a => rw [retreat,Register.rewind cap,Nat.add_sub_cancel,ih _ (by omega) (by omega),Nat.add_sub_add_right]

def move (a j : Nat) (z : Counts) :=
  if a ≤ j then ahead a z (j-a) else retreat a z (a-j)

theorem exact_move {a : Nat} (ok : a ≤ 103) (j : Nat) : move a j (seed a) = seed j := by
  rw [move]
  split
  next le => rw [advance,Nat.add_sub_of_le le]
  next gt => rw [reverse a _ ok (Nat.sub_le ..),Nat.sub_sub_self (by omega)]

def materialize (b f : Nat) := ((table b f).map seed).toArray

def lookup (b f : Nat) (data : Array Counts) (j : Nat) :=
  let k := entry b f j
  let a := address b f k
  move a j (data[k]?.getD (pack base))

theorem fetch (b f : Nat) {j : Nat} (mem : j ∈ targets) :
    lookup b f (materialize b f) j = seed j := by
  have ok := index b f mem
  simp only [lookup,materialize,table,List.getElem?_toArray,List.getElem?_map,
    List.getElem?_range ok,Option.map_some,Option.getD_some]
  exact exact_move ((target _).mp (inside ..)).2 _

end RCompress.Container.Tiles.Aggregate.Anchors

namespace RCompress.Container.Tiles.Aggregate.Anchors

theorem provider (b f : Nat) : Lookup.Good (lookup b f (materialize b f)) := by
  intro i big small
  exact fetch _ _ ((reachable _).mpr ⟨_,big,small,rfl⟩)

theorem time (p : Tariff) (t : Nat) {j : Nat} (ok : Asked j) :
    let b := t/p.backward
    let f := t/p.forward
    delay p (address b f (entry b f j)) j ≤ t :=
  (service ..).mpr (range _ _ ((reachable _).mpr ok))

theorem space (b f : Nat) : (materialize b f).size = slots b f := by
  simp [materialize,count]

def cached (b f : Nat) : Mixed → Option Word :=
  let data := materialize b f
  Lookup.probe (lookup b f data)

theorem correct (b f : Nat) (v : Mixed) : cached b f v = Aggregate.read 103 v.toNat :=
  Lookup.reference (provider b f) v

theorem load (b f : Nat) (v : Mixed) (c : Convention) :
    (cached b f v).map (initial c) = Aggregate.restore c v := by rw [correct];rfl

theorem inverse {c : Convention} {xs : Bytes} {v : Mixed} (ok : encode c xs = some v)
    (b f : Nat) : (cached b f v).map (initial c) = some xs := by
  rw [load,Aggregate.roundtrip ok]

end RCompress.Container.Tiles.Aggregate.Anchors
