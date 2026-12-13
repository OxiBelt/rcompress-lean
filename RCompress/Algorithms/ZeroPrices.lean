import RCompress.Algorithms.ZeroInterval

namespace RCompress.Deflate.Describe.Zeros
open RCompress.Deflate.Dynamic

abbrev Curve := List (Nat × Nat)

def curve (p : Prices) (t : Table) (n : Nat) : Curve :=
  (List.range 4).filterMap fun k => (cheapest p t n k).map (k,·)

def choicesAt (u : Curve) (c : Nat) := u.filterMap fun (k,v) =>
  if 0 < k → 0 < c then some (k*(c+7)+v) else none

def chargeAt (u : Curve) (c : Nat) := (choicesAt u c).minOn? id

def attainable (p : Prices) (n v : Nat) :=
  ∃ rs, Plan p none (List.replicate n 0) rs ∧ cost p rs = v

variable {p : Prices} {t : Table} {n k m largest : Nat} {u : Curve}

theorem curve_length (p : Prices) (t : Table) (n : Nat) : (curve p t n).length ≤ 4 :=
  List.length_filterMap_le ..

theorem curve_mem : (k,m) ∈ curve p t n ↔ k < 4 ∧ cheapest p t n k = some m := by
  simp [curve]

theorem choices_iff {c x : Nat} :
    x ∈ choicesAt u c ↔ ∃ k m, (k,m) ∈ u ∧ (0 < k → 0 < c) ∧ x = k*(c+7)+m := by
  simp only [choicesAt,List.mem_filterMap,Prod.exists]
  constructor
  · rintro ⟨i,j,mem,hit⟩
    split at hit
    next ok => cases hit;exact ⟨_,_,mem,ok,rfl⟩
    next => contradiction
  · rintro ⟨i,j,mem,ok,rfl⟩
    exact ⟨_,_,mem,ite_eq_left ok⟩

theorem cleared (p : Prices) : dropLong p 18 = 0 := by simp [dropLong]

theorem minimum (ok : Table.Valid t (dropLong p) 0 largest)
    (size : n ≤ largest) (small : n ≤ 318) :
    Minimum (attainable p n) (chargeAt (curve (dropLong p) t n) (p 18)) := by
  constructor
  · intro x got
    obtain ⟨i,j,mem,en,rfl⟩ := choices_iff.mp (List.minOn?_mem got)
    obtain ⟨_,hit⟩ := curve_mem.mp mem
    obtain ⟨l,rs,low,high,plan,rfl⟩ := (exact (cleared p) ok size i).sound _ hit
    exact rebuild (p := p) (prev := none) (n := n) (m := l) (k := i) (rs := rs)
      ⟨low,high,en,plan⟩
  · rintro y ⟨rs,plan,rfl⟩
    obtain ⟨i,l,xs,le,⟨low,high,en,valid⟩,costBound⟩ := three small plan
    obtain ⟨z,hit,wins⟩ := (exact (cleared p) ok size i).cover (cost (dropLong p) xs)
      ⟨l,xs,low,high,valid,rfl⟩
    have present : i*longPrice p+z ∈ choicesAt (curve (dropLong p) t n) (p 18) :=
      choices_iff.mpr ⟨i,z,curve_mem.mpr ⟨le,hit⟩,en,rfl⟩
    exact ⟨_,List.minOn?_eq_some_minOn (List.ne_nil_of_mem present),
      Nat.le_trans (List.apply_minOn_le_of_mem (f := id) present) (Nat.le_trans
        (Nat.add_le_add_left wins _) costBound)⟩

theorem piece_min (p : Prices) (n : Nat) :
    Minimum (attainable p n) ((piece p none 0 n).map Quote.price) := by
  have best := piece_best p none 0 n
  constructor
  · intro x h
    obtain ⟨v,hit,rfl⟩ := Option.map_eq_some_iff.mp h
    have valid := best.sound v hit
    exact ⟨v.commands,valid.1,valid.2.symm⟩
  · rintro y ⟨rs,plan,rfl⟩
    obtain ⟨q,hit,le⟩ := best.cover rs plan
    exact ⟨q.price,by rw [hit];rfl,le⟩

theorem Minimum.unique {P : Nat → Prop} {a b : Option Nat} (x : Minimum P a) (y : Minimum P b) :
    a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j =>
      obtain ⟨_,hit,_⟩ := x.cover _ (y.sound j rfl)
      contradiction
  | some i =>
    obtain ⟨j,hit,le⟩ := y.cover i (x.sound i rfl)
    obtain ⟨k,other,ge⟩ := x.cover j (y.sound _ hit)
    cases other
    rw [hit,Nat.le_antisymm le ge]

theorem same_price (ok : Table.Valid t (dropLong p) 0 largest)
    (size : n ≤ largest) (small : n ≤ 318) :
    chargeAt (curve (dropLong p) t n) (p 18) = (piece p none 0 n).map Quote.price :=
  (minimum ok size small).unique (piece_min p n)

end RCompress.Deflate.Describe.Zeros
