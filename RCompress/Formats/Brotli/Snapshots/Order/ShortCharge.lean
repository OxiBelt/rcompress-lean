import RCompress.Formats.Brotli.Snapshots.Order.ExactWidthSum

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

/-- P is the sum over the complete pages preceding the final page.
    W is the width of the final page alone. -/
structure Point where
  prior : Nat
  last : Nat
  deriving DecidableEq, BEq, Repr

namespace Point

def total (a : Point) := a.prior+a.last
def covers (a b : Point) := a.prior ≤ b.prior ∧ a.total ≤ b.total

instance (a b : Point) : Decidable (a.covers b) := by unfold covers;infer_instance

def payload (a : Point) (u t : Nat) := u*a.prior + (a.last*t+7)/8
def bytes (a : Point) (u t pages : Nat) :=
  (Narrow.space a.total*pages+7)/8 + a.payload u t

theorem costForm (a : Point) {t u : Nat} (size : t ≤ 8*u) :
    a.payload u t = ((8*u-t)*a.prior + t*a.total + 7)/8 := by
  have eq : (8*u-t)*a.prior + t*a.total = 8*(u*a.prior) + a.last*t := by
    rw [total,Nat.mul_add,←Nat.add_assoc,←Nat.add_mul,Nat.sub_add_cancel size,
      Nat.mul_assoc,Nat.mul_comm t a.last]
  rw [payload,eq];omega

theorem mono {a b : Point} (dom : a.covers b) {u t : Nat} (bound : t ≤ 8*u) (pages : Nat) :
    a.bytes u t pages ≤ b.bytes u t pages := by
  have header := Nat.mul_le_mul_right pages (monotone dom.2)
  have p := Nat.mul_le_mul_left (8*u-t) dom.1
  have s := Nat.mul_le_mul_left t dom.2
  rw [bytes,bytes,costForm _ bound,costForm _ bound]
  omega

theorem full (a : Point) (u pages : Nat) :
    a.bytes u (8*u) pages = (Narrow.space a.total*pages+7)/8 + u*a.total := by
  rw [bytes,costForm _ (Nat.le_refl _),Nat.sub_self,Nat.zero_mul,Nat.zero_add,Nat.mul_assoc]
  omega

theorem broken :
    let a : Point := ⟨7,0⟩
    let b : Point := ⟨5,3⟩
    a.total < b.total ∧ b.bytes 4 1 5 < a.bytes 4 1 5 := by decide +kernel

end Point

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
