import RCompress.Formats.Zstd.Joint.CountFold

namespace RCompress.Zstd.Joined.Stored.Compact.Layout

/-- Four local coordinates and the corresponding exclusive bounds. -/
structure Fields where
  phase : Nat
  run : Nat
  seq : Nat
  lit : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

def Fields.Fits (x b : Fields) :=
  x.phase < b.phase ∧ x.run < b.run ∧ x.seq < b.seq ∧ x.lit < b.lit

instance (x b : Fields) : Decidable (x.Fits b) := by unfold Fields.Fits;infer_instance

structure Place where
  group : Nat
  data : Fields
  deriving Repr, BEq, DecidableEq, Inhabited

def floorCount (w r : Nat) := if 32 ≤ w*r then 4096-w*(r+1) else 0

def groups (w : Nat) := 5+(4095/w+1)

def bounds (w : Nat) : Nat → Fields
  | 0 => ⟨1,1,1,4098⟩
  | 1 => ⟨3,131073,1,4098⟩
  | 2 => ⟨12,1,11307,1⟩
  | 3 => ⟨12,33537,11307,1⟩
  | 4 => ⟨12,97536,128,1⟩
  | r+5 => ⟨12,4096-w*r,quota (floorCount w r),w⟩

def Place.Valid (w : Nat) (x : Place) :=
  x.group < groups w ∧ x.data.Fits (bounds w x.group)

def room (w phase p s j : Nat) : Place :=
  ⟨j/w+5,phase,p,s,j%w⟩

def locate (w : Nat) (s : Position) : Place :=
  let x := Packed.slot s.key.lit
  match s.late with
  | .raw => ⟨0,0,0,0,x⟩
  | .pending _ b p true => ⟨1,b,p,0,x⟩
  | .pending a b p false =>
    let z := 3*a+b
    let m := fold s.prior s.key.seq
    match s.key.lit with
    | none => ⟨2,z,0,m,0⟩
    | some 0 =>
      if p < 33537 then ⟨3,z,p,m,0⟩ else ⟨4,z,p-33537,m,0⟩
    | some (j+1) => room w z p m j

variable {w i j l c p a b : Nat} {u : Bool}

theorem region (width : 0 < w) (hit : (litKind u).code i l = some (j+1))
    (within : p ≤ l) :
    j/w+5 < groups w ∧ p < 4096-w*(j/w) ∧ floorCount w (j/w) ≤ l := by
  obtain ⟨total,high⟩ := literal u hit (Nat.succ_pos _)
  have left := Nat.mul_div_le j w
  have right := Nat.lt_mul_div_succ j width
  have below : j/w ≤ 4095/w := Nat.div_le_div_right (by omega)
  refine ⟨by unfold groups;omega,by omega,?_⟩
  unfold floorCount
  split
  · have := high (by omega);omega
  · exact Nat.zero_le _

theorem lit_slots (u : Bool) (i l : Nat) : Packed.slot ((litKind u).code i l) < 4098 := by
  have bound := Packed.limit (litKind u) i l
  have eq : (litKind u).shape.stop = 4096 := by cases u <;> rfl
  omega

theorem range (width : 0 < w) {s : Position} (ok : Possible u s) :
    (locate w s).Valid w := by
  obtain ⟨i,t,key⟩ := s
  obtain ⟨l,c,limit,shape,eq⟩ := ok
  change i+l+3*c ≤ 131072 at limit
  change key = classify u i l c at eq
  change Shape l c t at shape
  subst key
  have wide : 5 ≤ groups w := Nat.le_add_right ..
  cases t with
  | raw =>
    exact ⟨show 0 < groups w by omega,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,lit_slots ..⟩
  | pending a b p last =>
    obtain ⟨lo,hi,small,condition⟩ := shape
    cases last with
    | true =>
      change (Place.mk 1 ⟨b,p,0,Packed.slot ((litKind u).code i l)⟩).Valid w
      exact ⟨show 1 < groups w by omega,hi,show p < 131073 by omega,Nat.le_refl _,lit_slots ..⟩
    | false =>
      have pos : 0 < c := by simp at condition;omega
      have phase : 3*a+b < 12 := by omega
      have folded := space pos limit (Nat.zero_le _)
      change _ < 11307 at folded
      simp only [locate,classify]
      cases hit : (litKind u).code i l with
      | none =>
        exact ⟨show 2 < groups w by omega,phase,Nat.le_refl _,folded,Nat.le_refl _⟩
      | some n =>
        cases n with
        | zero =>
          simp only
          split
          next head =>
            exact ⟨show 3 < groups w by omega,phase,head,folded,Nat.le_refl _⟩
          next tail =>
            exact ⟨show 4 < groups w by omega,phase,show p-33537 < 97536 by omega,
              distant pos limit (by omega),Nat.le_refl _⟩
        | succ j =>
          obtain ⟨id,run,lower⟩ := region width hit small
          exact ⟨id,phase,run,space pos limit lower,Nat.mod_lt _ width⟩

end RCompress.Zstd.Joined.Stored.Compact.Layout
