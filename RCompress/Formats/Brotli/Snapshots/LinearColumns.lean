import RCompress.Formats.Brotli.Snapshots.CountGrid

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

theorem steady {n : Nat} (h : 3 ≤ n) {q : State} (ok : Valid q) :
    edges n q = edges 3 q := by
  have direct {k : Nat} (large : 3 ≤ k) :
      Joint.alphabet.map (child k q) = Joint.alphabet.map (jump q) := by
    apply List.map_congr_left
    intro t mem
    have := Joint.widths mem
    simp only [Valid,child,clip,jump,step,Prod.mk.injEq] at ok ⊢
    split <;> split <;> omega
  rw [edges,edges,direct h,direct (Nat.le_refl _)]

theorem stableLayer {n : Nat} (h : 3 ≤ n) (prev : Array Nat) :
    layer n prev = layer 3 prev := by
  apply Array.toList_inj.mp
  simp only [layer,Array.toList_map,Array.toList_range]
  apply List.map_congr_left
  intro i hi
  rw [steady h (inGrid (List.mem_range.mp hi)).1]

/-- Positions are ordered by three times the Shift counter plus
    the Ferment counter. Six lanes are pure delays. -/
structure Row where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat
  h : Nat
  i : Nat
  j : Nat
  k : Nat
  l : Nat
  deriving Repr,BEq,DecidableEq

def Row.cells (v : Row) :=
  #[v.a,v.b,v.c,v.d,v.e,v.f,v.g,v.h,v.i,v.j,v.k,v.l]

def Row.next (v : Row) : Row :=
  ⟨v.a+(v.e+(v.i+(v.l+v.c))), v.a+(v.d+(v.g+v.j)), v.b+(v.e+(v.h+v.k)),
   v.a+(v.b+v.c),v.a,v.b, v.d+(v.e+v.f),v.d,v.e, v.g+(v.h+v.i),v.g,v.h⟩

theorem linear (v : Row) : layer 3 v.cells = v.next.cells := by
  apply Array.toList_inj.mp
  simp only [layer,Array.toList_map,Array.toList_range]
  rfl

def fast : Nat → Row
  | 0 | 1 => ⟨1,1,1, 1,1,1, 1,1,1, 1,1,1⟩
  | 2 => ⟨3,2,2, 2,1,1, 2,1,1, 2,1,1⟩
  | 3 => ⟨7,7,4, 7,3,2, 4,2,1, 4,2,1⟩
  | n+4 => (fast (n+3)).next

theorem three : counts 3 = #[7,7,4,7,3,2,4,2,1,4,2,1] := by decide +kernel

theorem fastEq (n : Nat) : counts n = (fast n).cells := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    by_cases h : 3 ≤ n
    · obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
      rw [counts,stableLayer h,ih,linear]
      rfl
    · cases n with
      | zero => decide +kernel
      | succ n =>
        cases n with
        | zero => decide +kernel
        | succ n =>
          have e : n = 0 := by omega
          subst n
          exact three

theorem fastRoot (n : Nat) : total n = (fast n).a := by
  rw [total,fastEq]
  rfl

end RCompress.Brotli.Snapshots
