import RCompress.Formats.Zstd.Reverse.MergeCopies
import RCompress.Algorithms.Waves.RebaseOracle
import RCompress.Algorithms.Waves.TokenJump
import RCompress.Algorithms.Waves.RebaseOptimum

namespace RCompress.Zstd.Backward.Fuse
open LZ Wave Rebase

variable {ts us : List Token} {xs ys : List Op} {cap d x y w : Nat}

theorem longer (a : Word cap (.copy d x) xs) (b : Word cap (.copy d y) ys) :
    Word cap (.copy d (x+y)) (xs++ys) := by
  obtain ⟨pos,first,eq,old⟩ := a
  obtain ⟨_,_,size,extra⟩ := b
  refine ⟨pos,by omega,by rw [List.length_append,eq,size],?_⟩
  intro i op h
  by_cases inside : i < xs.length
  · rw [List.getElem?_append_left inside] at h
    exact old _ _ h
  rw [List.getElem?_append_right (Nat.le_of_not_gt inside)] at h
  obtain ⟨k,safe,room,out⟩ := extra _ _ h
  exact ⟨k,Nat.le_trans safe (Nat.sub_le _ _),room,out⟩

theorem Coalesces.program (merge : Coalesces ts us)
    (ok : Program cap ts xs) : Program cap us xs := by
  induction merge generalizing xs with
  | nil => exact ok
  | push _ _ ih =>
    cases ok with
    | cons head tail => exact .cons head (ih tail)
  | join _ ih =>
    cases ok with
    | cons first tail =>
      cases ih tail with
      | cons second rest =>
        rw [← List.append_assoc]
        exact .cons (longer first second) rest

theorem Coalesces.required (merge : Coalesces ts us) :
    Rebase.required us = Rebase.required ts := by
  induction merge with
  | nil => rfl
  | push t _ ih => cases t <;> simp only [Rebase.required,ih]
  | join _ ih =>
    rw [Rebase.required,Rebase.required,← ih,Rebase.required]
    omega

theorem Coalesces.includes (merge : Coalesces ts us) (cap : Nat) (menu : List Mode) :
    routes cap ts menu ⊆ routes cap us menu := by
  intro tasks hit
  obtain ⟨_,ok,plan⟩ := routes_iff.mp hit
  exact routes_iff.mpr ⟨_,merge.program ok,plan⟩

theorem Coalesces.issues {p : Limits} {h v : Bytes} (merge : Coalesces ts us)
    (ok : Expands p h ts v) (fit : v.length ≤ p.maxLength)
    (room : Rebase.required ts ≤ cap) (wide : 0 < w) :
    Direct.Period.cost w cap us ≤ Direct.Period.cost w cap ts := by
  have prog := maximal ok room
  have ⟨run,len,_⟩ := Direct.optimal (Direct.live (prog.read ok) wide)
  rw [Direct.Period.result (merge.expands ok fit) wide,Direct.Period.result ok wide,← len]
  exact Direct.lower ((merge.program prog).keeps run)

end RCompress.Zstd.Backward.Fuse
