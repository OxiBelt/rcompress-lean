import RCompress.Algorithms.Waves.QuotientIndex

namespace RCompress.LZ.Wave.Rebase.Uniform

/-- Charge the maximum distance actually present, not a requested
    cap. An independent stream and schedule witness both coordinates. -/
def Attained (m : Mode) (d n hi c b : Nat) :=
  ∃ xs, Program hi [.copy d n] xs ∧ demand xs = c ∧
    ∃ tasks, Schedule [m] xs tasks ∧ tasks.length = b

def Efficient (m : Mode) (d n hi c b : Nat) :=
  Attained m d n hi c b ∧
    ∀ x y, Attained m d n hi x y → x ≤ c → y ≤ b → x = c ∧ y = b

abbrev Can (m : Mode) (d n c b : Nat) :=
  Within [.copy d n] [m] (fun _ => 1) b c

def LeastPair (m : Mode) (d n hi c b : Nat) :=
  c ≤ hi ∧ Can m d n c b ∧
    ∀ x y, x ≤ c → y ≤ b → Can m d n x y → x = c ∧ y = b

def frontier (m : Mode) (d n hi : Nat) :=
  ((curve m d n).list (hi/d)).map fun x => (x.1*d,x.2)

variable {m : Mode} {d n hi c b : Nat} {p : Limits} {h out : Bytes}

theorem Attained.can (pair : Attained m d n hi c b) : c ≤ hi ∧ Can m d n c b := by
  obtain ⟨xs,ok,rfl,tasks,legal,rfl⟩ := pair
  exact ⟨ok.bounded,_,Bounds.adjust ok (Nat.le_refl _),_,legal,Nat.le_of_eq (unit _)⟩

theorem witness (ok : Can m d n c b) (le : c ≤ hi) :
    ∃ x y, Attained m d n hi x y ∧ x ≤ c ∧ y ≤ b := by
  obtain ⟨xs,ok,tasks,legal,price⟩ := ok
  rw [unit] at price
  have live := Bounds.adjust ok (Nat.le_trans ok.bounded le)
  exact ⟨_,_,⟨_,live,rfl,_,legal,rfl⟩,ok.bounded,price⟩

theorem equivalent : Efficient m d n hi c b ↔ LeastPair m d n hi c b := by
  constructor
  · rintro ⟨pair,low⟩
    obtain ⟨cap,possible⟩ := pair.can
    refine ⟨cap,possible,?_⟩
    intro x y left right attainable
    obtain ⟨u,v,hit,a,e⟩ := witness attainable (Nat.le_trans left cap)
    have := low u v hit (by omega) (by omega)
    omega
  · rintro ⟨limit,ok,minimal⟩
    obtain ⟨x,y,hit,l,u⟩ := witness ok limit
    obtain ⟨rfl,rfl⟩ := minimal _ _ l u hit.can.2
    exact ⟨hit,fun _ _ pair a b => minimal _ _ a b pair.can.2⟩

theorem live (valid : Expands p h [.copy d n] out) (m : Mode) : (curve m d n).Live := by
  obtain ⟨_,_,ok,_,_⟩ := expands_cons.mp valid
  have pos := ok.1.2.1
  exact ⟨positive pos _,positive pos _⟩

end RCompress.LZ.Wave.Rebase.Uniform

namespace RCompress.LZ.Wave.Rebase.Uniform

variable {m : Mode} {d n hi c b : Nat} {p : Limits} {h out : Bytes}

theorem complete (valid : Expands p h [.copy d n] out) (wide : 0 < m.width) :
    (c,b) ∈ frontier m d n hi ↔ Efficient m d n hi c b := by
  let g := curve m d n
  have positiveG : g.Live := live valid m
  have pos : 0 < d := by
    obtain ⟨_,_,ok,_,_⟩ := expands_cons.mp valid
    exact ok.2.2.1
  rw [equivalent,frontier,List.mem_map]
  constructor
  · rintro ⟨⟨k,v⟩,hit,eq⟩
    cases eq
    obtain ⟨kp,withinCap,first,rfl⟩ := (Curve.mem positiveG).mp hit
    have base : g.base ≤ g.fee k := Nat.le_max_left ..
    have firstKey := (Curve.first positiveG kp).mp first
    have space := (Nat.le_div_iff_mul_le pos).mp withinCap
    refine ⟨space,(affordable valid wide).mpr ⟨base,Nat.le_of_eq (congrArg (· * d) firstKey)⟩,?_⟩
    intro x y cLim bLim yes
    obtain ⟨floor,need⟩ := (affordable valid wide).mp yes
    have ypos : 0 < y := Nat.lt_of_lt_of_le positiveG.2 floor
    have small := Nat.le_of_mul_le_mul_right (Nat.le_trans need cLim) pos
    have value : g.fee k ≤ y := (invert kp ypos).mpr ⟨floor,small⟩
    have amount : k ≤ rounds y g.mass :=
      Nat.le_trans (Nat.le_of_eq firstKey.symm) (rounds_antitone ypos bLim)
    exact ⟨Nat.le_antisymm cLim (Nat.le_trans (Nat.mul_le_mul_right _ amount) need),
      Nat.le_antisymm bLim value⟩
  · rintro ⟨below,yes,best⟩
    obtain ⟨floor,need⟩ := (affordable valid wide).mp yes
    let k := rounds b g.mass
    have kp := positive positiveG.1 b
    have bp : 0 < b := Nat.lt_of_lt_of_le positiveG.2 floor
    have cheaper : g.fee k ≤ b := (invert kp bp).mpr ⟨floor,Nat.le_refl _⟩
    have lo : 0 < g.fee k := Nat.lt_of_lt_of_le positiveG.2 (Nat.le_max_left ..)
    have h := (invert (g := g) kp lo).mp (Nat.le_refl _)
    have can : Can m d n (k*d) (g.fee k) :=
      (affordable valid wide).mpr ⟨h.1,Nat.mul_le_mul_right d h.2⟩
    obtain ⟨cEq,bEq⟩ := best _ _ need cheaper can
    have key : g.record k := (Curve.first positiveG kp).mpr (by rw [bEq])
    have cap := (Nat.le_div_iff_mul_le pos).mpr (Nat.le_trans need below)
    exact ⟨(k,g.fee k),(Curve.mem positiveG).mpr ⟨kp,cap,key,rfl⟩,Prod.ext cEq bEq⟩

theorem frontier_count (m : Mode) (d n hi : Nat) :
    (frontier m d n hi).length = (curve m d n).rank (hi/d) := by
  rw [frontier,List.length_map,Curve.size]

end RCompress.LZ.Wave.Rebase.Uniform
