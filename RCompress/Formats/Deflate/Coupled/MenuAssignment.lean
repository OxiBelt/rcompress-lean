import RCompress.Formats.Deflate.Coupled.MinimumMenu

namespace RCompress.Deflate.Coupled.Band
open RCompress.Deflate.Dynamic RCompress.Deflate.Dynamic.Floor Wire PrefixCode

open RCompress.Deflate.Learned

/-- The first five intervals are disjoint. Put the partly overlapping
    interval last so one ordering attains every storage budget. -/
def entry (j : Nat) :=
  match j with
  | 0 => model 0
  | 1 => model 1
  | 2 => model 2
  | 3 => model 3
  | 4 => wider
  | _ => model 4

def rank (i : Nat) :=
  if i < 15 then 0 else if i < 103 then 6 else if i < 118 then 1
  else if i < 133 then 2 else if i < 148 then 3 else if i < 153 then 5
  else if i < 241 then 6 else 4

def chain (n : Nat) := (List.range (min 6 n)).map entry
def credit (n i : Nat) := decide (rank i < min 6 n)

theorem grant {x : UInt8} (h : rank x.toNat < 6) :
    Carries (entry (rank x.toNat)) x ∧ (entry (rank x.toNat)).bitCount [.lit x] ≤ 96 := by
  have ok : Region x.toNat := by
    unfold rank at h
    unfold Region
    repeat' first | omega | split at h
  have eq : entry (rank x.toNat) = pick x := by
    unfold rank pick
    unfold Region at ok
    repeat' first | rfl | omega | split
  rw [eq]
  exact selected ok

theorem cap (bs : List Model) : coverage bs ≤ min 80 (15*bs.length) := by
  have full : Full (bs++menu) := by
    intro x h
    obtain ⟨b,mem,ok⟩ := six x h
    exact ⟨b,List.mem_append_right bs mem,ok⟩
  have le : coverage bs ≤ coverage (bs++menu) + (List.range 256).countP (fun _ => false) := by
    apply count_le_or
    intro i _ hit
    left
    rw [available,List.any_append,show bs.any _ = true from hit]
    rfl
  rw [positions full] at le
  simp at le
  exact Nat.le_min.mpr ⟨le,menuBound bs⟩

theorem allowance (n : Nat) :
    (List.range 256).countP (credit n) = min 80 (15*n) := by
  have compact : ∀ m : Fin 7,
      (List.range 256).countP (credit m.val) = min 80 (15*m.val) := by decide +kernel
  have h := compact ⟨min 6 n,by omega⟩
  have same : credit (min 6 n) = credit n := by
    funext i
    unfold credit
    rw [show min 6 (min 6 n) = min 6 n by omega]
  change (List.range 256).countP (credit (min 6 n)) = min 80 (15*min 6 n) at h
  rw [same] at h
  omega

theorem granted (n : Nat) (i : Nat) (hi : i < 256) (ok : credit n i) :
    available (chain n) i := by
  let x := UInt8.ofNat i
  have eq : x.toNat = i := by rw [UInt8.toNat_ofNat',Nat.mod_eq_of_lt hi]
  rw [← eq] at ok ⊢
  have rem : rank x.toNat < min 6 n := of_decide_eq_true ok
  obtain ⟨lit,c⟩ := grant (x := x) (by omega)
  have wire := Coupled.realize lit
  refine List.any_eq_true.mpr ⟨_,List.mem_map.mpr ⟨_,List.mem_range.mpr rem,rfl⟩,?_⟩
  exact validUse.mpr ⟨_,_,wire,by have := (unique wire).2.2;omega⟩

theorem frontier (n : Nat) :
    (chain n).length ≤ n ∧ coverage (chain n) = min 80 (15*n) ∧
    ∀ bs : List Model, bs.length ≤ n → coverage bs ≤ coverage (chain n) := by
  have low : (List.range 256).countP (credit n) ≤
      coverage (chain n) + (List.range 256).countP (fun _ => false) :=
    count_le_or (fun i hit ok => .inl (granted n i (List.mem_range.mp hit) ok))
  rw [allowance] at low
  simp at low
  have high := cap (chain n)
  have len : (chain n).length = min 6 n := by simp [chain]
  refine ⟨by omega,by omega,?_⟩
  intro bs le
  have := cap bs
  omega

end RCompress.Deflate.Coupled.Band
