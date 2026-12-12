import RCompress.Formats.Brotli.Choose

/-!
A constant instruction with one direct distance needs no payload
bits. The last command may stop immediately after its insertion.
Count this exceptional transition separately from full periods.
-/
namespace RCompress.Brotli.Uniform

structure Tile where
  i : Nat
  j : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Tile

def Valid (t : Tile) := 1 ≤ t.i ∧ t.i ≤ 5 ∧ 2 ≤ t.j ∧ t.j ≤ 9

instance (t : Tile) : Decidable t.Valid := by unfold Valid; infer_instance

def span (t : Tile) := t.i + t.j

def cmd (t : Tile) : Command := ⟨t.i,t.j,false⟩

inductive Covers (t : Tile) : Nat → Nat → Prop where
  | empty : Covers t 0 0
  | finalInsert : Covers t t.i 1
  | step {n k} : Covers t n k → Covers t (n+t.span) (k+1)

def fits (t : Tile) (n : Nat) : Bool := n%t.span == 0 || n%t.span == t.i

def count (t : Tile) (n : Nat) := n/t.span + if n%t.span = 0 then 0 else 1

variable {t : Tile} {n k : Nat}

theorem cmd_valid (ok : t.Valid) : t.cmd.Valid := by
  simp [cmd,Command.Valid]
  unfold Valid at ok
  omega

theorem silent (ok : t.Valid) : tailOf t.cmd = [] := by
  have left : (List.range 6).all (fun i => (Wire.Band.tailBits inserts i).isEmpty) = true :=
    by decide +kernel
  have right : (List.range 8).all (fun j => (Wire.Band.tailBits copies (j+2)).isEmpty) = true :=
    by decide +kernel
  unfold Valid at ok
  have l := List.all_eq_true.mp left t.i (List.mem_range.mpr (by omega))
  have r := List.all_eq_true.mp right (t.j-2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel ok.2.2.1] at r
  simp [tailOf,cmd,List.isEmpty_iff.mp l,List.isEmpty_iff.mp r]

theorem covers_iff (ok : t.Valid) :
    t.Covers n k ↔ t.fits n = true ∧ k = t.count n := by
  have small : t.i < t.span := by unfold Valid at ok; unfold span;omega
  have pos : 0 < t.span := by omega
  have ne : t.i ≠ 0 := Nat.ne_of_gt ok.1
  constructor
  · intro cov
    induction cov with
    | empty => simp [fits,count]
    | finalInsert => simp [fits,count,Nat.mod_eq_of_lt small,Nat.div_eq_of_lt small,ne]
    | @step n k _ ih =>
      simp only [fits,count,Nat.add_mod_right,Nat.add_div_right _ pos] at ih ⊢
      exact ⟨ih.1,by omega⟩
  · rintro ⟨yes,rfl⟩
    have all (d a c : Nat) (h : t.Covers a c) : t.Covers (a+t.span*d) (d+c) := by
      induction d with
      | zero => simpa using h
      | succ d ih =>
        rw [Nat.mul_succ,← Nat.add_assoc,show d+1+c=d+c+1 by omega]
        exact .step ih
    have eq := Nat.mod_add_div n t.span
    simp only [fits,Bool.or_eq_true,beq_iff_eq] at yes
    unfold count
    rcases yes with zero | last
    · rw [zero] at eq ⊢
      simpa only [eq,↓reduceIte] using all (n/t.span) 0 0 .empty
    · rw [last] at eq ⊢
      simpa only [eq,ne,↓reduceIte] using all (n/t.span) t.i 1 .finalInsert

theorem constrained (ok : t.Valid) (cov : t.Covers n k) : n ≤ 14*k ∧ k ≤ n := by
  unfold Valid at ok
  induction cov with
  | empty => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | finalInsert => omega
  | step _ ih => unfold span; omega

def menu : List Tile := (List.range 5).flatMap fun a =>
  (List.range 8).map fun b => ⟨a+1,b+2⟩

theorem menu_iff : t ∈ menu ↔ t.Valid := by
  rcases t with ⟨i,j⟩
  simp [menu,Valid]
  constructor
  · rintro ⟨a,ha,b,hb,rfl,rfl⟩;omega
  · intro h
    exact ⟨i-1,by omega,j-2,by omega,by omega,by omega⟩

theorem menu_size : menu.length = 40 := by decide +kernel

end Tile
end RCompress.Brotli.Uniform
