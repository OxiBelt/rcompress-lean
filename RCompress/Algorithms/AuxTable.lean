import RCompress.Algorithms.AuxCapacity

namespace RCompress.Brotli.Run.Aux

open Deflate.Describe.Joint (Tariff Amount)

def seed (j : Nat) : Option Choice := if j = 0 then some ⟨[],0⟩ else none

def init : Cells := Array.ofFn fun i : Fin 33 => seed i.val

def memo (f : Nat → Amount) := ((List.range 6).map f).toArray

def read (d : Array Amount) (i : Nat) := d[i]?.join

def makeRow (f : Nat → Amount) (t : Cells) : Cells :=
  let cached := memo f
  Array.ofFn fun i : Fin 33 => advance (read cached) t i.val

def solveTable (R : Tariff) : List Nat → Cells
  | [] => init
  | w::ws => makeRow (R w) (solveTable R ws)

variable {R : Tariff} {ws : List Nat} {j w : Nat} {t : Cells}

theorem seed_ok (R : Tariff) (j : Nat) : Exact R [] j (seed j) := by
  constructor
  · intro x hit
    rw [seed] at hit
    split at hit
    next zero =>
      cases hit;subst j
      exact ⟨⟨Nat.le_refl _,by simp [Small],rfl,0,rfl,rfl⟩,by simp [Trimmed,Closed]⟩
    next => contradiction
  · intro y ok
    obtain ⟨size,_,used,_⟩ := ok
    have nil : y.es = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero size)
    rw [nil,area_nil] at used
    subst j
    exact ⟨_,rfl,Nat.zero_le _⟩

theorem fresh (R : Tariff) : Correct R [] init := by
  intro k fit
  have live : k < 33 := Nat.lt_succ_of_le fit
  simpa [cell,init,live] using seed_ok R k

theorem cached (f : Nat → Amount) (i : Nat) (small : i < 6) : read (memo f) i = f i := by
  rw [read,memo,List.getElem?_toArray,List.getElem?_map,List.getElem?_range small]
  rfl

theorem reused (f : Nat → Amount) (t : Cells) (j : Nat) :
    advance (read (memo f)) t j = advance f t j := by
  have same (xs : List Nat) (fit : ∀ i ∈ xs, i < 6) :
      xs.filterMap (tryWidth (read (memo f)) t j) = xs.filterMap (tryWidth f t j) := by
    induction xs with
    | nil => rfl
    | cons d xs ih =>
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp fit
      rw [List.filterMap_cons,List.filterMap_cons,ih tail,tryWidth,tryWidth,cached _ d head]
  rw [advance,advance,same _ (fun _ => List.mem_range.mp)]

theorem next (ok : Correct R ws t) (w : Nat) : Correct R (w::ws) (makeRow (R w) t) := by
  intro j fit
  have live : j < 33 := Nat.lt_succ_of_le fit
  simpa [makeRow,cell,live,reused] using step ok w fit

theorem solved (R : Tariff) (ws : List Nat) : Correct R ws (solveTable R ws) := by
  induction ws with
  | nil => exact fresh R
  | cons w ws ih => exact next ih w

theorem cells (R : Tariff) (ws : List Nat) : (solveTable R ws).size = 33 := by
  cases ws <;> simp [solveTable,makeRow,init]

end RCompress.Brotli.Run.Aux
