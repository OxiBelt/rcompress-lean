import RCompress.Formats.Brotli.Snapshots.Pages.ScaledReader
import RCompress.Formats.Brotli.Snapshots.Pages.PageCharge

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow

namespace Ends

def Fields.bytes (a : Fields) := a.index.bytes.size+a.data.size

def headerBytes (u : Nat) (xs : List Nat) :=
  (Narrow.space (widths (8*u) xs).sum*amount (8*u) xs.length+7)/8

def cost (u : Nat) (xs : List Nat) :=
  headerBytes u xs + ((splitRows (8*u) xs).map Page.charge).sum

theorem exactCost (u : Nat) (xs : List Nat) : (build u xs).bytes = cost u xs := by
  rw [Fields.bytes,(measured u xs).1,(measured u xs).2]
  rfl

theorem sumBound (xs : List Nat) (k : Nat) (small : ∀ x ∈ xs, x ≤ k) :
    xs.sum ≤ k*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := small x List.mem_cons_self
    have rest := ih (fun y hy => small y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons,Nat.mul_succ,List.sum_cons]
    omega

theorem maxEntry {u : Nat} (pos : 0 < u) {xs : List Nat} (few : ∀ x ∈ xs, x < 16)
    (len : xs.length ≤ 32768) :
    amount (8*u) xs.length ≤ 4096 ∧
    (widths (8*u) xs).sum ≤ 4*amount (8*u) xs.length ∧
    Narrow.space (widths (8*u) xs).sum ≤ 15 := by
  have p : 0 < 8*u := by omega
  have low : amount (8*u) xs.length ≤ 4096 := (minimal p).mpr (by omega)
  have small (w) (mem : w ∈ widths (8*u) xs) : w ≤ 4 := by
    obtain ⟨ys,h,rfl⟩ := List.mem_map.mp mem
    exact Narrow.minimum.mpr fun x hx => few x (inherited p h hx)
  have a := sumBound _ 4 small
  rw [extent] at a
  exact ⟨low,a,Narrow.space_iff.mpr (by omega)⟩

theorem bounded {u : Nat} (pos : 0 < u) {xs : List Nat} (few : ∀ x ∈ xs, x < 16)
    (len : xs.length ≤ 32768) :
    headerBytes u xs ≤ 2*amount (8*u) xs.length ∧
    cost u xs + amount (8*u) xs.length ≤ Page.price (8*u) xs := by
  have le := (maxEntry pos few len).2.2
  have h := Nat.mul_le_mul_right (amount (8*u) xs.length) le
  unfold cost Page.price headerBytes
  omega

theorem saveBits {u : Nat} (pos : 0 < u) (xs : List Nat) :
    cost u xs < Page.charge xs ↔
      8*headerBytes u xs + fillTotal (8*u) xs < saved (8*u) xs + fill xs := by
  have eq := balance (by omega : 0 < 8*u) xs
  unfold cost
  unfold Page.price at eq
  omega

end Ends

end RCompress.Brotli.Snapshots.Page
