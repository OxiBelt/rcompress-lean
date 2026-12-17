import RCompress.Formats.Shared.Search.OperationClass

namespace RCompress.Shared.Search
open Brotli Brotli.Scalars

abbrev Key := Bytes × Nat

/-- A fixed transform can preproject the word once. For a shift,
    retain the invariant string and its unreduced phase. -/
def Family.source (f : Family) (word : Bytes) : Key :=
  match f with
  | .fixed a => (a.run word,0)
  | .moving mode =>
    let s := prepare mode word
    (s.key,s.origin)

def Family.target (f : Family) (core : Bytes) : Summary :=
  match f with
  | .fixed _ => ⟨core,1,0⟩
  | .moving mode => prepare mode core

def request (s : Summary) (p : Parameter) : Key :=
  (s.key,(s.origin+s.width-displacement p%s.width)%s.width)

theorem inversePhase {m x y : Nat} (a : x < m) (b : y < m) (d : Nat) :
    x = (y+m-d%m)%m ↔ (x+d)%m = y := by
  have h := subtract (Nat.mod_lt d (by omega : 0 < m)) b x
  rw [Nat.mod_add_mod,Nat.add_comm d x,Nat.mod_eq_of_lt a] at h
  exact h.symm

theorem requested (mode : Bool) (p : Parameter) (xs ys : Bytes) :
    Family.source (.moving mode) xs = request (Family.target (.moving mode) ys) p ↔
      applyUnits (.shift p.val) mode xs = ys := by
  simp only [Family.source,Family.target,request,compact,Prod.mk.injEq]
  rw [refines,← recoverWord mode (applyShift mode (displacement p) xs) ys,
    invariant,(law ..).2]
  apply and_congr_right
  intro key
  have x := phaseBound mode xs
  rw [period_eq key] at x
  rw [period_eq key]
  exact inversePhase x (phaseBound mode ys) _

theorem inverseLookup (f : Family) (p : Parameter) (xs ys : Bytes) :
    f.source xs = request (f.target ys) p ↔ (f.op p).run xs = ys := by
  cases f with
  | fixed a => simp [Family.source,Family.target,request,Nat.mod_one,Family.op]
  | moving mode => cases mode <;> exact requested ..

theorem sourceExtent (f : Family) (xs : Bytes) :
    (f.source xs).1.length = f.extent xs.length ∧ (f.source xs).2 < 2097152 := by
  cases f with
  | fixed a => exact ⟨Family.effectLength (.fixed a) 0 xs,by change 0 < 2097152;decide⟩
  | moving mode =>
    have h := keyCost mode xs
    exact ⟨h.1,h.2.1⟩

end RCompress.Shared.Search
