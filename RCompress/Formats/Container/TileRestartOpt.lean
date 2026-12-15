import RCompress.Formats.Container.TileRestart

namespace RCompress.Container.Tiles.Blocks.Restart

/-- Rank width when this group immediately follows another in its run. -/
def rate (c : Nat) (g : Word) := Range.bits (previous c [g]) c
def payload (c : Nat) (gs : List Word) := (gs.map (rate c)).sum
def premium (c : Nat) (g : Word) := fixedWidth c-rate c g
def opening (c d : Nat) (g : Word) := width d+premium c g

def fees (c d : Nat) : Plan → Nat
  | [] => 0
  | []::rs => fees c d rs
  | (g::_)::rs => opening c d g + fees c d rs

theorem rate_eq {c : Nat} (ok : 4 ≤ c) {g : Word} (live : 0 < span g) :
    rate c g = shortWidth c + (lead g).toNat*delta c := first ok _ [] live

theorem ceiling {c : Nat} (ok : 4 ≤ c) (g : Word) :
    rate c g ≤ fixedWidth c :=
  Range.cheaper (smallest ok [g]) c

theorem bill (c : Nat) (g : Word) (gs : List Word) :
    (emit (previous c) c (g::gs)).length = fixedWidth c + payload c gs := by
  induction gs generalizing g with
  | nil => simp [emit,Range.send,previous,fixedWidth,payload]
  | cons x xs ih =>
    rw [emit,List.length_append,ih,Range.send,Wire.low_length]
    have prev : previous c (x::xs) = previous c [x] := by cases x <;> rfl
    rw [prev]
    change _ + rate c x = fixedWidth c + (rate c x + payload c xs)
    omega

theorem charge {c : Nat} (ok : 4 ≤ c) (d : Nat) (g : Word) (gs : List Word) :
    width d+(emit (previous c) c (g::gs)).length = payload c (g::gs)+opening c d g := by
  have h := ceiling ok g
  rw [bill,opening,premium]
  change _ = rate c g + payload c gs + _
  omega

theorem irreducible {c : Nat} (ok : 4 ≤ c) (g : Word) :
    premium c g ≤ 2 := by
  have bounds := limits ok
  have atLeast : shortWidth c ≤ rate c g := Range.cheaper (limit ok [g]) c
  unfold premium
  omega

end RCompress.Container.Tiles.Blocks.Restart

namespace RCompress.Container.Tiles.Blocks.Restart

def Slices (d : Nat) (rs : Plan) :=
  ∀ xs ∈ rs, 0 < xs.length ∧ xs.length ≤ d

theorem split {c : Nat} (ok : 4 ≤ c) (a b : List Word)
    (valid : Valid (previous c) c (a++b)) :
    Valid (previous c) c a ∧ Valid (previous c) c b := by
  induction a with
  | nil => exact ⟨trivial,valid⟩
  | cons g a ih =>
    rw [List.cons_append,Valid] at valid
    obtain ⟨left,right⟩ := ih valid.2
    have low : previous c a ≤ previous c (a++b) := by
      rcases a with _|⟨_|x,xs⟩
      · exact smallest ok _
      · exact Nat.le_refl _
      · exact Nat.le_refl _
    exact ⟨⟨⟨Nat.le_trans low valid.1.1,valid.1.2⟩,left⟩,right⟩

theorem permit {c d : Nat} (ok : 4 ≤ c) {rs : Plan}
    (valid : Valid (previous c) c rs.flatten)
    (small : Slices d rs) : Legal c d rs := by
  induction rs with
  | nil => intro _ h;contradiction
  | cons xs rs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp small
    rw [List.flatten_cons] at valid
    have both := split ok _ _ valid
    exact List.forall_mem_cons.mpr ⟨⟨both.1,head⟩,ih both.2 tail⟩

theorem decompose {c d : Nat} (ok : 4 ≤ c) {rs : Plan} (small : Slices d rs) :
    (wire c d rs).length = payload c rs.flatten + fees c d rs := by
  rw [wire,List.length_append,tagCost]
  induction rs with
  | nil => simp [body,payload,fees]
  | cons xs rs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp small
    cases xs with
    | nil => simp at head
    | cons g gs =>
      have rest := ih tail
      have first := charge ok d g gs
      have sum : payload c ((g::gs)++rs.flatten) = payload c (g::gs)+payload c rs.flatten := by
        simp [payload,Nat.add_assoc]
      change _ + (emit (previous c) c (g::gs) ++ body c rs).length = _
      rw [List.length_append,List.length_cons,Nat.succ_mul,List.flatten_cons,sum,fees]
      omega

theorem compare {c d : Nat} (ok : 4 ≤ c) {xs ys : Plan}
    (a : Slices d xs) (b : Slices d ys) (same : xs.flatten = ys.flatten) :
    (wire c d xs).length ≤ (wire c d ys).length ↔ fees c d xs ≤ fees c d ys := by
  rw [decompose ok a,decompose ok b,same]
  omega

end RCompress.Container.Tiles.Blocks.Restart

namespace RCompress.Container.Tiles.Blocks.Restart

def longest : Plan := [[blank 4,marked 4],[blank 4]]
def earlier : Plan := [[blank 4],[marked 4,blank 4]]

theorem counterexample :
    longest.flatten = earlier.flatten ∧
    Legal 4 2 longest ∧ Legal 4 2 earlier ∧
    (wire 4 2 longest).length = 13 ∧ (wire 4 2 earlier).length = 12 := by
  have good : Valid (previous 4) 4 longest.flatten := by
    apply saturated (by decide)
    intro g mem
    simp only [longest,List.flatten_cons,List.flatten_nil,List.cons_append,List.nil_append] at mem
    simp at mem
    rcases mem with rfl|rfl|rfl <;> decide +kernel
  have a : Slices 2 longest := by simp [Slices,longest]
  have b : Slices 2 earlier := by simp [Slices,earlier]
  exact ⟨rfl,permit (by decide) good a,permit (by decide) good b,by decide +kernel⟩

end RCompress.Container.Tiles.Blocks.Restart
