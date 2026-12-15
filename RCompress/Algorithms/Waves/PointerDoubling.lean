import RCompress.Algorithms.Waves.SymbolicLanes

namespace RCompress.LZ.Wave

/-- A masked-out or invalid lane has no effect. Invalid local
    addresses cannot occur under the description invariant. -/
def route (table : Array Cell) : Cell → Cell
  | .lane j => table[j]?.getD (.lane j)
  | terminal => terminal

def jump (cs : List Cell) :=
  let old := cs.toArray
  cs.map (route old)

def power (cs : List Cell) : Nat → List Cell
  | 0 => cs
  | r+1 => jump (power cs r)

/-- The independent serial walk counts single predecessor edges. -/
def walk (cs : List Cell) : Nat → Cell → Cell
  | 0,z => z
  | n+1,z => route cs.toArray (walk cs n z)

theorem jump_length (cs : List Cell) : (jump cs).length = cs.length := by simp [jump]

theorem power_length (cs : List Cell) (r : Nat) : (power cs r).length = cs.length := by
  induction r <;> simp [power,jump_length, *]

theorem twice (cs : List Cell) (z : Cell) :
    route (jump cs).toArray z = route cs.toArray (route cs.toArray z) := by
  cases z with
  | literal | history => rfl
  | lane i =>
    simp only [route,jump,List.getElem?_toArray,List.getElem?_map]
    cases eq : cs[i]? <;> simp [route,eq]

theorem additive (cs : List Cell) (n m : Nat) (z : Cell) :
    walk cs (n+m) z = walk cs m (walk cs n z) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ,walk,ih,walk]

theorem logarithmic (cs : List Cell) (r : Nat) (z : Cell) :
    route (power cs r).toArray z = walk cs (2^r) z := by
  induction r generalizing z with
  | zero => rfl
  | succ r ih =>
    rw [power,twice,ih,ih,Nat.pow_succ,Nat.mul_two,additive]

end RCompress.LZ.Wave

namespace RCompress.LZ.Wave

variable {cs : List Cell} {h out : Bytes} {i : Nat} {a b : Cell}

theorem located (eq : cs[i]? = some a) : route cs.toArray (.lane i) = a := by
  rw [route,List.getElem?_toArray,eq];rfl

theorem transit (safe : a.Earlier h.length i) (inside : i < cs.length)
    (spec : Describes h out cs) :
    (route cs.toArray a).Earlier h.length i ∧
      (route cs.toArray a).read h out = a.read h out := by
  cases a with
  | literal | history => exact ⟨safe,rfl⟩
  | lane j =>
    change j < i at safe
    have atJ := List.getElem?_eq_getElem (show j < cs.length by omega)
    obtain ⟨yes,same⟩ := spec.valid _ _ atJ
    rw [located atJ]
    refine ⟨?_,same⟩
    cases eq : cs[j] <;> rw [eq] at yes <;> simp only [Cell.Earlier] at yes ⊢ <;>
      first | exact yes | omega

theorem doubled (spec : Describes h out cs) : Describes h out (jump cs) := by
  refine ⟨(jump_length cs).trans spec.length,?_⟩
  intro i c hit
  rw [jump,List.getElem?_map] at hit
  obtain ⟨a,initial,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨safe,same⟩ := spec.valid _ _ initial
  have inside := (List.getElem?_eq_some_iff.mp initial).choose
  obtain ⟨earlier,read⟩ := transit safe inside spec
  exact ⟨earlier,read.trans same⟩

theorem invariant (spec : Describes h out cs) (r : Nat) :
    Describes h out (power cs r) := by
  induction r with
  | zero => exact spec
  | succ r ih => exact doubled ih

def materialize (h : Bytes) (xs : List Op) (r : Nat) :=
  issue h (power (compile xs) r)

theorem materialized {xs : List Op} (ok : execute h xs = some out) (r : Nat) :
    materialize h xs r =
      if (power (compile xs) r).all ready then some out else none :=
  issued (invariant (description ok) r)

end RCompress.LZ.Wave

namespace RCompress.LZ.Wave

/-- One-based coordinates leave zero for a resolved descriptor. -/
def Cell.address : Cell → Nat
  | .lane j => j+1
  | _ => 0

theorem terminal (a : Cell) : ready a ↔ a.address = 0 := by
  cases a <;> simp [Cell.address,ready]

variable {cs : List Cell} {h v : Bytes} {a : Cell} {i : Nat}

theorem earlier {n : Nat} (h : a.Earlier n i) : a.address ≤ i := by
  cases a with
  | lane => exact h
  | _ => exact Nat.zero_le _

theorem declines (ok : Describes h v cs) (inside : a.address ≤ cs.length) :
    (route cs.toArray a).address ≤ a.address - 1 := by
  cases a with
  | literal | history => exact Nat.le_refl _
  | lane i =>
    have get := List.getElem?_eq_getElem (show i < cs.length from inside)
    rw [located get]
    exact earlier (ok.valid _ _ get).1

theorem progress (ok : Describes h v cs) (inside : a.address ≤ cs.length) (n : Nat) :
    (walk cs n a).address ≤ a.address-n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := declines ok (a := walk cs n a) (by omega)
    rw [walk];omega

theorem solved (ok : Describes h v cs) {r : Nat} (fit : cs.length ≤ 2^r) :
    (power cs r).all ready := by
  rw [List.all_eq_true]
  intro a mem
  obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp mem
  have le := (List.getElem?_eq_some_iff.mp atI).choose
  rw [power_length] at le
  have zero := progress ok (a := .lane i) le (2^r)
  rw [← logarithmic,located atI,Cell.address] at zero
  rw [terminal]
  omega

theorem full {xs : List Op} {r : Nat} (ok : execute h xs = some v) (fit : xs.length ≤ 2^r) :
    materialize h xs r = some v := by
  rw [materialized ok,ite_eq_left (solved (description ok) (by rw [count];exact fit))]

end RCompress.LZ.Wave
