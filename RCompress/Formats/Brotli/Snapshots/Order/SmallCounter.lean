import RCompress.Formats.Brotli.Snapshots.Order.ResidentCounts

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Zeta

def byte : Counter UInt8 := ⟨UInt8.ofNat,UInt8.toNat⟩
def word : Counter UInt16 := ⟨UInt16.ofNat,UInt16.toNat⟩

theorem byteSafe (b : Nat) : byte.Exact b ↔ b < 2^8 := by
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro e
    have := h (2^8) e
    simp [byte] at this
  · intro h k le
    exact UInt8.toNat_ofNat'.trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt le h))

theorem wordSafe (b : Nat) : word.Exact b ↔ b < 2^16 := by
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro e
    have := h (2^16) e
    simp [word] at this
  · intro h k le
    exact UInt16.toNat_ofNat'.trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt le h))

variable {n : Nat} {xs : List Nat}

theorem peak (bound : ∀ x ∈ xs, x < 2^n) :
    xs.countP (fun v => contains v (2^n-1)) = xs.length := by
  apply List.countP_eq_length.mpr
  intro x hx
  have pos := Nat.two_pow_pos n
  have lt : 2^n-1 < 2^n := by omega
  have sub : members n x ⊆ members n (2^n-1) := by
    rw [top]
    exact fun _ h => List.mem_range.mpr (present.mp h).1
  have yes := (subsetKey ..).mpr sub
  rwa [decoded (bound x hx),decoded lt] at yes

theorem sharp {α : Type} (c : Counter α) {bits : Nat}
    (range : ∀ v, c.get v < 2^bits) (bound : ∀ x ∈ xs, x < 2^n) {a : Array α}
    (accurate : ∀ m, m < 2^n → c.read a m = xs.countP (fun v => contains v m)) :
    xs.length < 2^bits := by
  have topBit := Nat.two_pow_pos n
  rw [←peak bound,←accurate _ (by omega : 2^n-1 < 2^n),Counter.read]
  cases a[2^n-1]? with
  | none => exact Nat.two_pow_pos _
  | some v => exact range v

theorem fitsByte (bound : ∀ x ∈ xs, x < 2^n) :
    (∃ a, ∀ m, m < 2^n → byte.read a m = xs.countP (fun v => contains v m)) ↔
    xs.length < 256 := by
  refine ⟨fun ⟨_,h⟩ => sharp (bits := 8) byte UInt8.toNat_lt bound h,fun h => ?_⟩
  exact ⟨byte.tabulate n xs,fun _ lo => Counter.covers ((byteSafe _).mpr h) bound lo⟩

theorem fitsWord (bound : ∀ x ∈ xs, x < 2^n) :
    (∃ a, ∀ m, m < 2^n → word.read a m = xs.countP (fun v => contains v m)) ↔
    xs.length < 65536 := by
  refine ⟨fun ⟨_,h⟩ => sharp (bits := 16) word UInt16.toNat_lt bound h,fun h => ?_⟩
  exact ⟨word.tabulate n xs,fun _ lo => Counter.covers ((wordSafe _).mpr h) bound lo⟩

end Zeta

end Pages

end RCompress.Brotli.Snapshots.OrderDP
