import RCompress.Formats.Zstd.Reverse.GroupedPlanner
import RCompress.Algorithms.Waves.FrontierOutputCost

namespace RCompress.Zstd.Backward.Deferred.Route
open LZ Wave Wave.Joint

structure Charges where
  n : Nat
  floor : Nat
  full : Nat
  restore : Nat
  deriving Repr, DecidableEq

def account (h : Hash) (xs : List Cell) : Charges :=
  let k : (Joint.Row.order State Unit).Key := Grouped.key h
  let m := k.tag.meter xs.zipIdx
  let entries := xs.zipIdx
  let kept := (entries.reverse.filter (k.inside m.1)).length
  let count := (entries.map fun x =>
    (Preference.Key.read m.1 (h x.1.code.state)).length).sum
  ⟨xs.length,kept*(kept-1),m.2,count⟩

def Charges.estimated (z : Charges) (test scan extra : Nat) :=
  test*z.full+scan*z.restore+extra*z.n

def Charges.limit (z : Charges) (test scan : Nat) :=
  if z.n = 0 then 0 else (test*z.floor+z.n-1-(test*z.full+scan*z.restore))/z.n

theorem Charges.works (z : Charges) (test scan extra : Nat) (live : 0 < z.n) :
    extra < z.limit test scan ↔ z.estimated test scan extra < test*z.floor := by
  rw [limit,ite_eq_right (by omega),estimated,Nat.lt_div_iff_mul_lt live]
  omega

theorem full (h : Hash) (xs : List Cell) :
    (account h xs).full ≤ (Joint.Row.order State Unit).cost xs := by
  change ((Grouped.key h).tag.meter xs.zipIdx).2 ≤ _
  rw [Preference.Key.measured]
  exact (Grouped.key h).calls xs

theorem budget (h : Hash) (xs : List Cell) :
    (account h xs).restore = (Grouped.key h).tag.inspections xs.zipIdx := by
  simp only [account,Preference.Key.stored,Preference.Key.inspections]
  rfl

theorem lower (h : Hash) (xs : List Cell) :
    (account h xs).floor ≤ (Joint.Row.order State Unit).cost xs := by
  let k : (Joint.Row.order State Unit).Key := Grouped.key h
  have eq := (Joint.Row.order State Unit).output_cost xs
  have len : (xs.zipIdx.reverse.filter (k.inside (k.tag.meter xs.zipIdx).1)).length =
      ((Joint.Row.order State Unit).prune xs).length := by
    rw [k.tag.stored,k.restore,← List.length_map (f := Prod.fst),Preference.indexed]
  change _ * (_-1) ≤ _
  exact len.symm ▸ eq

theorem cheaper (h : Hash) (xs : List Cell) (test scan extra : Nat)
    (live : 0 < (account h xs).n) (inside : extra < (account h xs).limit test scan) :
    (account h xs).estimated test scan extra < test*(Joint.Row.order State Unit).cost xs :=
  Nat.lt_of_lt_of_le (((account h xs).works test scan extra live).mp inside)
    (Nat.mul_le_mul_left test (lower h xs))

end RCompress.Zstd.Backward.Deferred.Route
