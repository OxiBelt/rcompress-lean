import RCompress.Oracle.TrainingRows

namespace RCompress.Deflate.Variant.Enumeration.Small
open PrefixCode
open RCompress.Brotli.Write.Train (Model)
open RCompress.Brotli.Write.Train.Oracle (feasibleRows)

structure Case where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  short : Nat
  long : Nat
  deriving Repr

def flags : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (flags n).flatMap fun xs => [false::xs,true::xs]

theorem flags_iff {n : Nat} {xs : List Bool} : xs ∈ flags n ↔ xs.length = n := by
  induction n generalizing xs with
  | zero => simp [flags]
  | succ n ih =>
    cases xs with
    | nil => simp [flags]
    | cons x xs => cases x <;> simp [flags,ih]

theorem flag_volume (n : Nat) : (flags n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have double (xs : List (List Bool)) :
        (xs.flatMap fun ys => [false::ys,true::ys]).length = xs.length*2 := by
      induction xs with
      | nil => rfl
      | cons a as ih => simp [ih,Nat.add_mul]
    rw [flags,double,ih,Nat.pow_succ]

/-- A 1-bit distance for every match. The four literals, end and
    length 257 must all be present. True selects the alternate. -/
def bill (v : Case) (route : List Bool) (ws : List Nat) :=
  v.a * width ws 0 + v.b * width ws 1 + v.c * width ws 2 + v.d * width ws 3 +
    width ws 4 + (v.short + route.count true) * (width ws 5 + 5) +
    route.count false * width ws 6 + v.short + route.length

def required (f : List Bool) :=
  if false ∈ f then [0,1,2,3,4,5,6] else [0,1,2,3,4,5]

def catalogue (n : Nat) :=
  let ordinary := feasibleRows 7 [0,1,2,3,4,5,6]
  let free := feasibleRows 7 [0,1,2,3,4,5]
  (flags n).flatMap fun f => (if false ∈ f then ordinary else free).map (f,·)

def run (v : Case) := (catalogue v.long).minOn? fun p => bill v p.1 p.2

variable {v : Case} {n : Nat} {xs : List Bool} {ws : List Nat}

theorem enumerates :
    (xs,ws) ∈ catalogue n ↔ xs.length = n ∧ Model 7 (required xs) ws := by
  simp only [catalogue,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  have eq (f : List Bool) :
      (if false ∈ f then feasibleRows 7 [0,1,2,3,4,5,6] else feasibleRows 7 [0,1,2,3,4,5]) =
        feasibleRows 7 (required f) := by unfold required;split <;> rfl
  simp only [eq,flags_iff,RCompress.Brotli.Write.Train.Oracle.exhaustive]
  grind

attribute [local irreducible] catalogue bill

theorem exact (len : xs.length = v.long) (ok : Model 7 (required xs) ws) :
    ∃ ys us, run v = some (ys,us) ∧ ys.length = v.long ∧ Model 7 (required ys) us ∧
      bill v ys us ≤ bill v xs ws := by
  have mem := enumerates.mpr ⟨len,ok⟩
  let fee := fun p : List Bool × List Nat => bill v p.1 p.2
  let best := (catalogue v.long).minOn fee (List.ne_nil_of_mem mem)
  have most : best ∈ catalogue v.long := List.minOn_mem ..
  have lower : fee best ≤ fee (xs,ws) := List.apply_minOn_le_of_mem mem
  have hit := (enumerates (xs := best.1) (ws := best.2)).mp most
  exact ⟨best.1,best.2,List.minOn?_eq_some_minOn _,hit.1,hit.2,lower⟩

end RCompress.Deflate.Variant.Enumeration.Small
