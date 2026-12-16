import RCompress.Formats.Zstd.Joint.KeyFrontier

namespace RCompress.Zstd.Joined.Stored.Compact.Layout.Plane.Examples
open Octets

def sample (xs : Array Word) : Job := ⟨columns xs,Octets.split 0,List.range xs.size⟩

def eight := sample #[257,258,259,256,65537,65538,65539,65536]
def ten := sample #[257,258,259,256,512,65537,65538,65539,65536,131072]

def alternative : List Plane := [.b,.c,.a,.d,.e]

theorem complete : Plane.Complete alternative := by
  intro p;cases p <;> simp [alternative]

theorem prices :
    costs 4 [eight] all = (11,4) ∧ costs 4 [eight] alternative = (12,3) ∧
    bill id [ten] alternative = 15 ∧ bill id [ten] all = 16 := by decide +kernel

def left (x : Job) (p : Plane) :=
  (x.indices.filter (pass x.store x.query p)).length

theorem first (p : Plane) : left ten .a = 4 ∧ (p ≠ .a → 4 < left ten p) := by
  cases p <;> decide +kernel

def test (ps : List Plane) : Bool :=
  let x := costs 4 [eight] ps
  let y := bill id [ten] ps
  decide ((11 ≤ x.1 ∧ 4 ≤ x.2 ∨ 12 ≤ x.1 ∧ 3 ≤ x.2) ∧
    15 ≤ y ∧ (ps.head? = some .a → 16 ≤ y))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
theorem grid : menu.all test = true := by decide +kernel

theorem cover (ps : List Plane) (ok : Complete ps) :
    let p := costs 4 [eight] ps
    (11 ≤ p.1 ∧ 4 ≤ p.2 ∨ 12 ≤ p.1 ∧ 3 ≤ p.2) ∧
    15 ≤ bill id [ten] ps ∧ (ps.head? = some .a → 16 ≤ bill id [ten] ps) := by
  have found := List.all_eq_true.mp grid _ (included ok)
  simp only [test,costs] at found
  have data := of_decide_eq_true found
  have x := drops id [eight] ps
  have y := drops (compact 4) [eight] ps
  have z := drops id [ten] ps
  have head : (firsts all ps).head? = ps.head? := by
    cases ps with
    | nil => rfl
    | cons p ps => rw [firsts,ite_eq_left (full p),List.head?_cons,List.head?_cons]
  rw [head] at data
  simp only [costs]
  exact ⟨by omega,Nat.le_trans data.2.1 z,fun h => Nat.le_trans (data.2.2 h) z⟩

end RCompress.Zstd.Joined.Stored.Compact.Layout.Plane.Examples
